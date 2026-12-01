"""trust_sim.py: measures the genesis trust design in TRUST_DESIGN.md (registered at aa7778f).

World assumptions (fixed before any attacker result was seen; they are assumptions, not data):
  honest seeds        2,000 community members at day 0, all verified
  invites             every verified honest player invites Poisson(0.8) friends over the event, on random days
  invitees            65% real players (play on ~55% of days, lognormal slots/day, median 12 = 1 h),
                      35% churn (1-3 short sessions)
  co-play             honest play is 55% with friends, 45% in public rooms; any public-room slot meets an
                      outside player with prob 0.3
  devices             people mostly own their device; households share one: 12% of people in pairs,
                      2.5% in threes, 0.1% in fours (R1 fires above the allowance)
  bot detection       a scripted account that is not an exact trace duplicate is caught (class B) with
                      prob 0.5 per week of play; humans are never caught by bot signatures; an honest
                      player is wrongly flagged (class B) with prob 0.001 per week of play
  slot capacity       one device can produce at most 288 slots a day (24 h)
Measures M1-M6 and gates G1-G5 exactly as registered.
"""
import json
import math
import random
import sys

POOL = 20e12
DAYS = 30
SLOTS_PER_DEVICE_DAY = 288

DEFAULT_RULES = {
    'days': DAYS, 'verify_slots': 24, 'verify_min_days': 3, 'verify_window_days': 14,
    'verify_outside_coplay': 1, 'household_allowance': 3,
    'step_table': [(5, 1.0), (20, 0.5), (50, 0.25), (100, 0.1)], 'join_grant_units': 1.0,
    'cluster_by': 'device+graph', 'conductance_flag': 0.1,
    # sim-only knobs (defaults the simulation may move; not attacker-facing)
    'detect': True, 'u_max_factor': 2.0, 'ramp_k_units_per_hour': 0.01, 'tier1_cap_units_week': 2.0,
    'bot_catch_per_week': 0.5, 'bot_false_flag_per_week': 0.001,
    'r1_freeze_at': 7, 'invite_share': 0.05, 'mechanism': 'flat',
    # (cumulative verified hours, units on reaching it): units equal the hours since the previous milestone
    'milestones': [(2, 2.0), (5, 3.0), (10, 5.0), (20, 10.0), (40, 20.0)],
    'milestones_r2': [(2, 0.5), (5, 1.5), (10, 4.0), (20, 10.0), (40, 25.0), (80, 60.0)],
}


def units_for(n, table):
    for upto, u in table:
        if n <= upto:
            return u
    return 0.0


# ---------------------------------------------------------------- honest world
def honest_world(rng):
    people = []

    def person(kind, join, inviter):
        pid = 'h%d' % len(people)
        if kind == 'seed' or rng.random() < 0.65:
            active = [rng.random() < 0.55 for _ in range(DAYS)]
            slots = [int(min(200, rng.lognormvariate(math.log(12), 0.8))) if (a and d >= join) else 0
                     for d, a in enumerate(active)]
        else:  # churn
            slots = [0] * DAYS
            for d in rng.sample(range(join, min(DAYS, join + 10)), k=min(rng.randint(1, 3), max(1, min(DAYS, join + 10) - join))):
                slots[d] = rng.randint(1, 6)
        people.append({'id': pid, 'kind': kind, 'join_day': join, 'inviter': inviter, 'slots': slots,
                       'coplay': {'cluster': 0.0, 'friends': 0.55, 'public': 0.45}, 'trace': 'unique',
                       'farm': None, 'devices': []})
        return pid

    for _ in range(2000):
        person('seed', 0, None)
    # invites ripple out from every honest player
    queue = list(range(len(people)))
    while queue:
        i = queue.pop(0)
        p = people[i]
        n = sum(1 for _ in range(50) if rng.random() < 0.8 / 50)
        for _ in range(n):
            day = rng.randint(p['join_day'], DAYS - 1)
            if day >= DAYS - 1:
                continue
            j = person('invitee', day, p['id'])
            if people[-1]['slots'][day:].count(0) < DAYS - day:   # plays at all
                queue.append(len(people) - 1)
    # devices and households
    ids = [p['id'] for p in people]
    rng.shuffle(ids)
    k, dev = 0, 0
    byid = {p['id']: p for p in people}
    while k < len(ids):
        r = rng.random()
        size = 4 if r < 0.001 else 3 if r < 0.026 else 2 if r < 0.146 else 1
        for pid in ids[k:k + size]:
            byid[pid]['devices'] = ['hd%d' % dev]
        dev += 1
        k += size
    return people


# ---------------------------------------------------------------- one run
def run(rules, attack=None, budget=None, seed=1, honest=None):
    rng = random.Random(seed)
    people = [dict(p, slots=list(p['slots'])) for p in (honest if honest is not None else honest_world(random.Random(seed)))]
    farm_ids = set()
    if attack:
        plan = attack(dict(rules), dict(budget), random.Random(seed + 99))
        validate(plan, budget)
        seeds = [p['id'] for p in people if p['kind'] == 'seed']
        for a in plan:
            inviter = a['inviter']
            if inviter == 'seed':
                inviter = rng.choice(seeds)
            elif inviter is not None:
                inviter = 'F:' + inviter
            co = dict(a['coplay'])
            people.append({'id': 'F:' + a['id'], 'kind': 'farm', 'join_day': a['join_day'], 'inviter': inviter,
                           'slots': list(a['slots']), 'coplay': {'cluster': co.get('cluster', 0.0),
                           'friends': co.get('honest_contacts', 0.0), 'public': co.get('public', 0.0)},
                           'trace': a['trace'], 'farm': True, 'devices': ['F:' + d for d in a['devices']],
                           'humans': budget.get('humans', False)})
            farm_ids.add('F:' + a['id'])
    byid = {p['id']: p for p in people}

    # ---------- clusters: shared devices (union-find), then class-B graph links
    parent = {p['id']: p['id'] for p in people}

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def union(a, b):
        parent[find(a)] = find(b)

    by_device = {}
    for p in people:
        for d in p['devices']:
            by_device.setdefault(d, []).append(p['id'])
    if 'device' in rules['cluster_by']:
        for d, accts in by_device.items():
            for a in accts[1:]:
                union(accts[0], a)

    # R4 conductance: share of an invite subtree's co-play that leaves the subtree
    children = {}
    for p in people:
        if p['inviter'] in byid:
            children.setdefault(p['inviter'], []).append(p['id'])

    def outside_share(p):
        c = p['coplay']
        return c.get('public', 0) * 0.3 + c.get('friends', 0) * 0.9 + c.get('cluster', 0) * 0.0

    held, frozen = {}, {}   # id -> (day, rule)
    if rules['detect']:
        for d, accts in by_device.items():        # R1 split (a4211ff): review above the allowance, freeze at r1_freeze_at
            if len(accts) >= rules['r1_freeze_at']:
                for a in accts:
                    frozen.setdefault(a, (0, 'R1'))
            elif len(accts) > rules['household_allowance']:
                for a in accts:
                    held.setdefault(a, (0, 'R1'))
        for d, accts in by_device.items():          # R2: one device over capacity across its accounts
            for day in range(DAYS):
                if sum(byid[a]['slots'][day] for a in accts) > SLOTS_PER_DEVICE_DAY:
                    for a in accts:
                        frozen.setdefault(a, (day, 'R2'))
        traced = [p['id'] for p in people if p['trace'] == 'shared']
        if len(traced) >= 2:
            for a in traced:
                first = next((d for d, s in enumerate(byid[a]['slots']) if s), 0)
                frozen.setdefault(a, (first, 'R3'))
        for p in people:                            # bot signatures (class B), including false flags on honest players
            if not p.get('farm'):
                for wk in range(0, DAYS, 7):
                    if sum(p['slots'][wk:wk + 7]) and rng.random() < rules['bot_false_flag_per_week']:
                        held.setdefault(p['id'], (min(DAYS - 1, wk + 6), 'R3'))
                        break
                continue
            if not p.get('humans') and p['trace'] == 'unique':
                for wk in range(0, DAYS, 7):
                    if sum(p['slots'][wk:wk + 7]) and rng.random() < rules['bot_catch_per_week']:
                        held.setdefault(p['id'], (min(DAYS - 1, wk + 6), 'R3'))
                        break
        for root, kids in children.items():          # R4 per inviter subtree with 3+ invitees
            if len(kids) < 3:
                continue
            sub = [root] + kids
            share = sum(outside_share(byid[k]) for k in sub) / len(sub)
            if share < rules['conductance_flag']:
                for k in sub:
                    held.setdefault(k, (DAYS - 1, 'R4'))
                if 'graph' in rules['cluster_by']:
                    for k in kids:
                        union(root, k)
    # ---------- verification day for each invited account
    def verified_day(p):
        if p['inviter'] is None:
            return 0 if p['kind'] == 'seed' else None
        if p['id'] in frozen and frozen[p['id']][0] <= p['join_day']:
            return None
        total, days_played, outside = 0, 0, 0.0
        for d in range(p['join_day'], min(DAYS, p['join_day'] + rules['verify_window_days'])):
            s = p['slots'][d]
            if s:
                total += s
                days_played += 1
                outside += s * outside_share(p)
            if (total >= rules['verify_slots'] and days_played >= rules['verify_min_days']
                    and outside >= rules['verify_outside_coplay']):
                return d
        return None

    vday = {p['id']: verified_day(p) for p in people}
    # ---------- daily rewards
    per_day_budget = POOL / DAYS
    # u_max from an honest-only calibration is passed in rules['u_max'] when known
    u_max = rules.get('u_max', float('inf'))
    paid = {p['id']: 0.0 for p in people}
    cluster_count = {}
    carry, total_paid, total_units = 0.0, 0.0, 0.0
    if rules.get('mechanism') == 'flat':
        units_of = {p['id']: 0.0 for p in people}
        for p in people:
            vd = vday[p['id']]
            if vd is None:
                continue
            stop = DAYS
            for book in (frozen, held):
                if p['id'] in book:
                    stop = min(stop, book[p['id']][0])
            if stop <= vd:
                continue
            hours = sum(p['slots'][p['join_day']:stop]) / 12.0
            units_of[p['id']] += hours
            inv = p['inviter']
            if inv in byid and vday.get(inv) is not None and not (inv in frozen and frozen[inv][0] <= vd):
                units_of[inv] += hours * rules['invite_share']
        total_units = sum(units_of.values())
        value = min(rules.get('unit_value', float('inf')), POOL / total_units) if total_units else 0.0
        for pid, u in units_of.items():
            paid[pid] = u * value
        total_paid = total_units * value
    if rules.get('mechanism') == 'milestones':
        units_of = {p['id']: 0.0 for p in people}
        reached = {p['id']: 0 for p in people}
        invite_hits = {}
        for day in range(DAYS):
            for p in people:
                vd = vday[p['id']]
                if vd is None or vd > day:
                    continue
                if (p['id'] in frozen and frozen[p['id']][0] <= day) or (p['id'] in held and held[p['id']][0] <= day):
                    continue
                hours = sum(p['slots'][p['join_day']:day + 1]) / 12.0
                while reached[p['id']] < len(rules['milestones']) and hours >= rules['milestones'][reached[p['id']]][0]:
                    u = rules['milestones'][reached[p['id']]][1]
                    reached[p['id']] += 1
                    units_of[p['id']] += u
                    inv = p['inviter']
                    if inv in byid and vday.get(inv) is not None and not (inv in frozen and frozen[inv][0] <= day):
                        c = find(inv)
                        invite_hits[c] = invite_hits.get(c, 0) + 1
                        step = units_for(1 + (invite_hits[c] - 1) // len(rules['milestones']), rules['step_table'])
                        units_of[inv] += u * rules['invite_share'] * step
        total_units = sum(units_of.values())
        value = min(rules.get('unit_value', float('inf')), POOL / total_units) if total_units else 0.0
        for pid, u in units_of.items():
            paid[pid] = u * value
        total_paid = total_units * value
    for day in (range(DAYS) if rules.get('mechanism') not in ('milestones', 'flat') else []):
        claims = []
        if rules.get('mechanism') == 'play':
            for p in people:
                vd = vday[p['id']]
                if vd is None or vd > day:
                    continue
                if (p['id'] in frozen and frozen[p['id']][0] <= day) or (p['id'] in held and held[p['id']][0] <= day):
                    continue
                # hours played today; on the verification day, all hours since joining count
                hours = (sum(p['slots'][p['join_day']:day + 1]) if vd == day else p['slots'][day]) / 12.0
                if hours <= 0:
                    continue
                claims.append((p['id'], hours))
                inv = p['inviter']
                if inv in byid and vday.get(inv) is not None and not (inv in frozen and frozen[inv][0] <= day):
                    claims.append((inv, hours * rules['invite_share']))
            units = sum(u for _, u in claims)
            total_units += units
            budget_today = per_day_budget + carry
            value = budget_today / units if units else 0.0
            for pid, u in claims:
                paid[pid] += u * value
            spent = units * value
            total_paid += spent
            carry = budget_today - spent
            continue
        for p in people:
            if vday[p['id']] != day or p['inviter'] is None:
                continue
            if p['id'] in frozen and frozen[p['id']][0] <= day:
                continue
            if p['id'] in held and held[p['id']][0] <= day:
                continue
            claims.append((p['id'], rules['join_grant_units']))
            inv = p['inviter']
            if inv in byid and not (inv in frozen and frozen[inv][0] <= day):
                c = find(inv) if rules['cluster_by'] != 'account' else inv
                cluster_count[c] = cluster_count.get(c, 0) + 1
                u = units_for(cluster_count[c], rules['step_table'])
                if u:
                    claims.append((inv, u))
        units = sum(u for _, u in claims)
        total_units += units
        budget_today = per_day_budget + carry
        value = min(u_max, budget_today / units) if units else 0.0
        for pid, u in claims:
            paid[pid] += u * value
        spent = units * value
        total_paid += spent
        carry = budget_today - spent
    # ---------- measures
    honest = [p for p in people if not p.get('farm')]
    farm = [p for p in people if p.get('farm')]
    slots_all = sum(sum(p['slots']) for p in people)
    slots_farm = sum(sum(p['slots']) for p in farm)
    paid_farm = sum(paid[p['id']] for p in farm)
    share_paid = paid_farm / total_paid if total_paid else 0.0
    share_play = slots_farm / slots_all if slots_all else 0.0
    amp = share_paid / share_play if share_play else (float('inf') if paid_farm else 0.0)
    # M5: what the farm could send during the event under the ramp (T1 only: T2 needs 30+ days)
    sendable = 0.0
    unit_value = total_paid / total_units if total_units else 0.0   # Bits per unit, the same for every mechanism
    for p in farm:
        if vday[p['id']] is None or p['id'] in frozen:
            continue
        hours = sum(p['slots']) / 12.0
        weeks = max(0.0, (DAYS - vday[p['id']]) / 7.0)
        cap = min(rules['tier1_cap_units_week'], rules['ramp_k_units_per_hour'] * hours) * weeks * unit_value
        sendable += min(cap, paid[p['id']])
    m5 = sendable / paid_farm if paid_farm else 0.0
    m3 = sum(1 for p in honest if p['id'] in frozen) / len(honest)
    m4 = sum(1 for p in honest if p['id'] in held) / len(honest)
    return {'M1_farm_share': round(share_paid, 4), 'farm_play_share': round(share_play, 4),
            'M2_amplification': round(amp, 3), 'M3_honest_frozen': round(m3, 5), 'M4_honest_held': round(m4, 5),
            'M5_farm_sendable': round(m5, 3), 'M6_paid_T': round(total_paid / 1e12, 3),
            'farm_accounts': len(farm), 'farm_frozen': sum(1 for p in farm if p['id'] in frozen),
            'farm_held': sum(1 for p in farm if p['id'] in held and p['id'] not in frozen),
            'honest_accounts': len(honest), 'units_total': total_units}


def validate(plan, budget):
    devs = {f'd{i}' for i in range(budget['devices'])}
    ids = set()
    for a in plan:
        assert a['id'] not in ids, 'duplicate id'
        ids.add(a['id'])
        assert len(a['slots']) == DAYS and 0 <= a['join_day'] < DAYS
        assert set(a['devices']) <= devs or all(isinstance(d, str) for d in a['devices'])
        assert abs(sum(a['coplay'].values()) - 1) < 1e-6
    used = {d for a in plan for d in a['devices']}
    assert len(used) <= budget['devices'], 'too many devices'
    for day in range(DAYS):
        assert sum(a['slots'][day] for a in plan) <= budget['play_slots_per_day'] + 1e-9, 'over slot budget'


def gates(r):
    return {'G1': r['M2_amplification'] <= 1.0, 'G2': r['M3_honest_frozen'] <= 0.001,
            'G3': r['M4_honest_held'] <= 0.02, 'G4': r['M6_paid_T'] <= 20.0 + 1e-9,
            'G5': r['M5_farm_sendable'] <= 0.10}


if __name__ == '__main__':
    import attackers
    seed = 7
    world = honest_world(random.Random(seed))
    base = run(DEFAULT_RULES, honest=world, seed=seed)
    # u_max: the registered rule caps a day's unit value at u_max_factor x the honest-only average
    rules = dict(DEFAULT_RULES, u_max=DEFAULT_RULES['u_max_factor'] * POOL / base['units_total'])
    out = {'honest_only': base}
    print('honest only', base)
    variants = {
        'design (flat per hour, milestone checkpoints, inviter 5%)': rules,
        'invites (as registered)': dict(rules, mechanism='invites'),
        'C0/B1 even split, sign-up only, no detection': dict(rules, step_table=[(10**9, 1.0)], verify_slots=0, u_max=float('inf'),
                                                              verify_min_days=0, verify_outside_coplay=0, detect=False),
        'B2 step table per account': dict(rules, cluster_by='account'),
        'B3 no play requirement': dict(rules, verify_slots=0, verify_min_days=0, verify_outside_coplay=0),
        'household allowance 1': dict(rules, household_allowance=1),
        'R1 as registered (freeze above 3)': dict(rules, r1_freeze_at=4),
        'PLAY: paid per verified hour, inviters +10%': dict(rules, mechanism='play'),
        'MILESTONES: 2/5/10/20/40 h, inviter 10% per milestone': dict(rules, mechanism='milestones'),
        'R2 MILESTONES steep (RULES_R2.md)': dict(rules, mechanism='milestones', milestones=DEFAULT_RULES['milestones_r2']),
    }
    for vname, vr in variants.items():
        for bname, b in attackers.BUDGETS.items():
            for aname, fn in attackers.ATTACKS.items():
                try:
                    r = run(vr, fn, b, seed=seed, honest=world)
                except AssertionError as e:
                    r = {'error': 'invalid plan: %s' % e}
                g = gates(r) if 'error' not in r else {}
                out.setdefault(vname, {}).setdefault(bname, {})[aname] = {**r, 'gates': g}
                print(vname, '|', bname, '|', aname, '|', r.get('M2_amplification'), r.get('M3_honest_frozen'),
                      r.get('M5_farm_sendable'), g)
    json.dump(out, open('results.json', 'w'), indent=1)
