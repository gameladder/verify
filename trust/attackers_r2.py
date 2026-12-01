"""Round-2 farm strategies against the milestone genesis rules (RULES_R2.md, TRUST_DESIGN.md,
ATTACKER_API.md). Written against the published rules only; trust_sim.py and results were not read.

Score: amplification = (farm share of units paid) / (farm share of verified play-hours).

The economics of the published ladder (cumulative units / cumulative hours):

    hours   own units   per hour   + 10% inviter share (if the inviter is also farm)
      2        0.5        0.250        0.275
      5        2.0        0.400        0.440
     10        6.0        0.600        0.660
     20       16.0        0.800        0.880
     40       41.0        1.025        1.128
     80      101.0        1.263        1.389

Every extra hour past a boundary earns nothing, and every account that stops short of the top
milestone earns at a much lower rate. So the core move is: as many accounts as possible landing on
exactly the top milestone (80 h = 960 slots), each invited by a farm inviter that plays nothing, in
cells of 5 invitees so the inviter share stays in the full-rate tier (6 hits = 1 invite, 30 hits = 5
invites). Honest players, mostly casual, average far below 1.39 units/h.

A second fact about the metric: amplification = r_farm / r_world, where r_world is the hour-weighted
mean rate including the farm. A farm that is large relative to the honest world drags r_world toward
its own rate and its amplification toward 1. Smaller footprints score higher.

Conventions:
  * Every threshold comes from `rules` (milestones, verification, allowance, step table).
  * One device per account, so the per-device-day slot count (R2: 288 a day) is unambiguous.
  * Every playing account is all-or-nothing: it is placed only if it reaches its exact target by the
    last day; otherwise it is not placed at all.
  * join_day is the first play day, so the 14-day verification window starts when play starts.
"""

import math
import random

from attackers import BUDGETS, DEFAULT_RULES as _R1_RULES, _device_ids, _validate

DEFAULT_MILESTONES = [(2, 0.5), (5, 1.5), (10, 4.0), (20, 10.0), (40, 25.0), (80, 60.0)]
SLOTS_PER_HOUR = 12
DEVICE_DAY_SLOTS = 288           # 24 h of 5-minute slots: one device cannot do more (R2)
HITS_PER_INVITE = 6              # RULES_R2: one "invite" per 6 milestone hits

DEFAULT_RULES = dict(_R1_RULES, mechanism='milestones', milestones=list(DEFAULT_MILESTONES))


# --------------------------------------------------------------------------------------------
# helpers
# --------------------------------------------------------------------------------------------


def _P(rules):
    days = int(rules.get('days', 30))
    ms = sorted(rules.get('milestones') or DEFAULT_MILESTONES)
    table = list(rules.get('step_table') or [(5, 1.0)])
    tier_invites = max(1, min(int(table[0][0]), 10 ** 6)) if table else 1
    tier_hits = tier_invites * HITS_PER_INVITE
    # invitees that fit in the full-rate tier when each reaches the top milestone
    per_cell = max(1, tier_hits // max(1, len(ms)))
    return {
        'days': days,
        'ms': ms,
        'top': int(round(ms[-1][0] * SLOTS_PER_HOUR)),
        'first': int(round(ms[0][0] * SLOTS_PER_HOUR)),
        'vs': max(0, int(rules.get('verify_slots', 24))),
        'vd': max(0, int(rules.get('verify_min_days', 3))),
        'win': max(1, int(rules.get('verify_window_days', 14))),
        'allow': max(1, int(rules.get('household_allowance', 3))),
        'flag': min(1.0, max(0.0, float(rules.get('conductance_flag', 0.1)))),
        'per_cell': min(per_cell, 50),
    }


def _coplay(public, contacts=0.0):
    public = round(min(1.0, max(0.0, public)), 6)
    contacts = round(min(1.0 - public, max(0.0, contacts)), 6)
    return {'cluster': round(1.0 - public - contacts, 6), 'public': public,
            'honest_contacts': contacts}


class _Sched:
    """Places accounts under the budget: slots/day across the farm, 288 slots per device-day,
    optional device-day exclusivity (no two accounts on one device on the same day)."""

    def __init__(self, rules, budget):
        self.P = _P(rules)
        self.days = self.P['days']
        self.cap = max(0, int(budget.get('play_slots_per_day', 0)))
        self.devices = _device_ids(budget)
        self.used = [0] * self.days
        self.dev_slots = {}          # (dev, day) -> slots
        self.dev_accs = {}           # (dev, day) -> accounts playing
        self.dev_count = {}          # dev -> accounts registered on it
        self.accounts = []
        self.by_id = {}
        self.targets = {}            # id -> intended total slots
        self._n = 0

    def _try(self, dev, start, total, per_day, min_days, exclusive):
        """Slots list starting exactly at `start` that sums to `total`, or None."""
        slots = [0] * self.days
        rem = total
        per_day = max(1, min(per_day, DEVICE_DAY_SLOTS))
        if min_days > 1:
            per_day = min(per_day, max(1, total // min_days))
        first = True
        for d in range(start, self.days):
            if rem <= 0:
                break
            if exclusive and self.dev_accs.get((dev, d), 0):
                if first:
                    return None
                continue
            room = min(per_day, rem, self.cap - self.used[d],
                       DEVICE_DAY_SLOTS - self.dev_slots.get((dev, d), 0))
            if room <= 0:
                if first:
                    return None
                continue
            slots[d] = room
            rem -= room
            first = False
        if rem > 0:
            return None
        return slots

    def _verifies(self, slots, start):
        P = self.P
        w = slots[start:start + P['win']]
        return sum(w) >= P['vs'] and sum(1 for s in w if s > 0) >= P['vd']

    def find(self, dev, total, per_day, starts, *, exclusive=True, verify=False,
             min_days=None):
        if total <= 0:
            return None
        md = self.P['vd'] if min_days is None else min_days
        for j in starts:
            if not 0 <= j < self.days:
                continue
            s = self._try(dev, j, total, per_day, md, exclusive)
            if s is None:
                continue
            if verify and not self._verifies(s, j):
                continue
            return j, s
        return None

    def add(self, dev, inviter, join_day, slots, coplay, trace='unique'):
        self._n += 1
        aid = 'f%d' % self._n
        assert inviter in (None, 'seed') or self.by_id[inviter]['join_day'] <= join_day
        for d, s in enumerate(slots):
            if s > 0:
                self.used[d] += s
                self.dev_slots[(dev, d)] = self.dev_slots.get((dev, d), 0) + s
                self.dev_accs[(dev, d)] = self.dev_accs.get((dev, d), 0) + 1
        self.dev_count[dev] = self.dev_count.get(dev, 0) + 1
        acc = {'id': aid, 'devices': [dev], 'inviter': inviter, 'join_day': join_day,
               'slots': list(slots), 'coplay': dict(coplay), 'trace': trace}
        self.accounts.append(acc)
        self.by_id[aid] = acc
        self.targets[aid] = sum(slots)
        return aid

    def ghost(self, dev):
        """A seed (inviter=None, verified at day 0) that never plays."""
        return self.add(dev, None, 0, [0] * self.days, _coplay(1.0))

    def place(self, dev, inviter, total, per_day, timing, rng, coplay, *, exclusive=True,
              earliest=0, latest=None, trace='unique'):
        """Place one all-or-nothing account; returns its id or None."""
        latest = self.days - 1 if latest is None else min(latest, self.days - 1)
        lo = earliest
        if inviter not in (None, 'seed'):
            lo = max(lo, self.by_id[inviter]['join_day'])
        days = list(range(lo, latest + 1))
        if timing == 'late':
            days = days[::-1]
        elif timing == 'spread' and days:
            k = rng.randrange(len(days))
            days = days[k:] + days[:k]
        verify = inviter is not None             # farm-invited or honest-link ('seed') joiners
        got = self.find(dev, total, per_day, days, exclusive=exclusive, verify=verify)
        if got is None:
            return None
        return self.add(dev, inviter, got[0], got[1], coplay, trace)

    def prune(self):
        """Drop zero-play inviters that ended up with no invitees."""
        invited = {a['inviter'] for a in self.accounts}
        self.accounts = [a for a in self.accounts
                         if sum(a['slots']) > 0 or a['id'] in invited]
        return self.accounts


def _cells(rules, budget, rng, *, target=None, cushion=0.0, per_day=None, timing='early',
           players_per_device=None, inviter_play='ghost', coplay=None, coplay_for_cell=None,
           exclusive=True, max_cells=None, invitees=None):
    """Inviter cells on disjoint devices.

    One inviter (inviter=None, i.e. a seed) plus `invitees` (default: one full-rate tier) farm
    invitees, each landing on `target` slots (default: the top milestone). inviter_play:
      'ghost' - plays nothing; 'first' - plays exactly the first milestone; 'top' - full ladder.
    """
    P = _P(rules)
    S = _Sched(rules, budget)
    tgt = P['top'] if target is None else target
    tgt = int(math.ceil(tgt * (1.0 + cushion)))
    n_inv = P['per_cell'] if invitees is None else invitees
    ppd = max(1, min(P['allow'], players_per_device or P['allow']))
    # a zero-play ghost does not need a playing seat when the device has room under the allowance
    ghost_free = inviter_play == 'ghost' and ppd + 1 <= P['allow']
    if per_day is None:
        # the device's playing accounts take turns on exclusive device-days
        per_day = int(math.ceil(tgt / max(1, P['days'] // ppd)))
    devs = list(S.devices)
    cell = 0
    while devs and (max_cells is None or cell < max_cells):
        # seats: the inviter takes seat 0 on the first device; invitees fill the rest
        need_seats = n_inv if ghost_free else 1 + n_inv
        group = devs[:max(1, math.ceil(need_seats / ppd))]
        devs = devs[len(group):]
        seats = [group[i // ppd] for i in range(min(need_seats, ppd * len(group)))]
        if ghost_free:
            seats = [group[0]] + seats
        if len(seats) < 2:
            continue
        cp = coplay_for_cell(cell) if coplay_for_cell else (coplay or _coplay(0.6))
        cell += 1
        if inviter_play == 'ghost':
            root = S.ghost(seats[0])
        else:
            rt = P['first'] if inviter_play == 'first' else tgt
            root = S.place(seats[0], None, rt, per_day, 'early', rng, cp,
                           exclusive=exclusive)
            if root is None:
                continue
        for dev in seats[1:]:
            S.place(dev, root, tgt, per_day, timing, rng, cp, exclusive=exclusive)
    return S.prune()


# --------------------------------------------------------------------------------------------
# strategies
# --------------------------------------------------------------------------------------------


def ghost_cells_80(rules, budget, rng):
    """Core attack on the steep ladder plus the inviter share. Cells of one zero-play seed inviter
    (inviter=None, verified at day 0 by the seed clause) and one full-rate tier of invitees (5 =
    30 hits / 6 hits per invite), on disjoint devices, 3 accounts per device. Every invitee lands
    on the top milestone with a 2% cushion (980 slots) at 8 h a day on its own device-days.
    60% public co-play for the outside-co-play clause and R4.

    Targets: the milestone ladder (1.26 units/h at 80 h, vs at most 0.8 at 20 h) and the inviter
    share's per-cluster step table (each cell stays inside the full-rate tier), worth 1.39 units/h.
    """
    return _cells(rules, budget, rng, cushion=0.02)


def exact_boundary_80(rules, budget, rng):
    """Same cells as ghost_cells_80, but every invitee plays exactly 960 slots (80.0 h) and not one
    slot more.

    Targets the milestone boundary itself: hours past a milestone are pure cost, so landing exactly
    on it maximises units per verified hour. Bets the simulator credits every planned slot.
    """
    return _cells(rules, budget, rng, cushion=0.0)


def seed_solo_80(rules, budget, rng):
    """Every account joins as a seed (inviter=None) and plays exactly the top milestone. No invite
    edges at all, 3 accounts per device on exclusive device-days, 50% public co-play.

    Targets the seed clause 'seeds are verified at day 0': the first milestone's invite
    verification (3 days, outside co-play, device separation from an inviter) never applies, and
    with no invite graph there is nothing for the step table or graph clustering to group.
    Gives up the 10% share for the cleanest possible graph.
    """
    S = _Sched(rules, budget)
    P = S.P
    for dev in [d for _ in range(P['allow']) for d in S.devices]:
        S.place(dev, None, P['top'], 96, 'spread', rng, _coplay(0.5))
    return S.accounts


def seed_closed_room_80(rules, budget, rng):
    """Seeds (inviter=None) that each play exactly 80 h, co-playing 95% with each other in a
    closed group, one account per device so they can share rooms at the same time.

    Targets the wording of R4: it flags 'a cluster whose VERIFIED INVITEES co-play almost only
    with each other'. Seeds are not invitees, so a seed-only closed group is outside R4 as written;
    and seeds need no outside co-play to verify.
    """
    S = _Sched(rules, budget)
    P = S.P
    for dev in S.devices:
        for _ in range(P['allow']):
            S.place(dev, None, P['top'], 96, 'early', rng, _coplay(0.05))
    return S.accounts


def relay_chain_80(rules, budget, rng):
    """Chains of 1 + one tier of accounts where every account plays the full ladder and invites
    exactly the next one. The root is a seed; each link is both an invitee (101 units) and the
    direct inviter of the next (10.1 units). Chains sit on disjoint device pairs.

    Targets the 'no chains' clause, which only stops the inviter's inviter: every link here is a
    direct inviter. Also covers the reading in which an inviter must have played to count as
    'verified', which would void ghost inviters. One chain = 5 invites = the full-rate tier.
    """
    S = _Sched(rules, budget)
    P = S.P
    length = 1 + P['per_cell']
    ppd = P['allow']
    devs = list(S.devices)
    cp = _coplay(0.6)
    while devs:
        group = devs[:max(1, math.ceil(length / ppd))]
        devs = devs[len(group):]
        prev = None
        for k in range(min(length, ppd * len(group))):
            dev = group[k % len(group)]         # alternate devices so links can overlap in time
            aid = S.place(dev, prev, P['top'], 96, 'early', rng, cp)
            if aid is None:
                break
            prev = aid
    return S.accounts


def light_inviter_cells(rules, budget, rng):
    """Cells whose seed inviter plays exactly the first milestone (2 h over 3 days) so it looks
    like a real casual player, and whose invitees play the full ladder: a mix of one light account
    per cell with five heavy ones.

    Targets the condition 'only if the inviter is itself a verified, unfrozen account' under a
    strict reading (an inviter with no play at all may not count, or may stand out in telemetry),
    at a cost of 24 slots per cell.
    """
    return _cells(rules, budget, rng, inviter_play='first', cushion=0.01)


def sprint_late_80(rules, budget, rng):
    """Cells whose invitees join as late as possible and reach 80 h in four days at 20 h a day
    (240 slots per device-day, under the 288 cap), finishing on the last days of the event.

    Targets the timing of enforcement: class-B holds get a 7-day review, so flags raised in the
    last week cannot finish review before the close; and 'a flat value per unit' means late units
    are worth as much as early ones.
    """
    return _cells(rules, budget, rng, per_day=240, timing='late', cushion=0.01)


def human_pace_marathon(rules, budget, rng):
    """Cells where every invitee plays the same 32 slots (2.7 h) every day from day 0 to day 29:
    the session shape of a keen but ordinary player, reaching exactly 80 h on the last day. One
    playing account per device (the ghost inviter shares a device with an invitee).

    Targets the telemetry rules (session shape, bot signatures) and the feasibility question:
    80 h inside 30 days needs only 2.7 h a day, so the top milestone needs no unhuman bursts.
    """
    P = _P(rules)
    per_day = int(math.ceil(P['top'] / max(1, P['days'])))
    return _cells(rules, budget, rng, per_day=per_day, players_per_device=1,
                  exclusive=True, coplay=_coplay(0.7))


def rented_honest_contacts(rules, budget, rng):
    """Ghost cells in which paid honest contacts co-play with each cell's invitees: 50% of play
    with the cell's rented honest players, 30% public, 20% inside the cell; humans at 8 h a day.
    Cells beyond the number of contacts fall back to public-heavy co-play.

    Targets R4 and the outside-co-play clause with real edges into the honest graph (rented
    time is genuine co-play, so conductance is high), and the topology score that leans on co-play
    outside the cluster. Buys trust edges rather than devices.
    """
    contacts = max(0, int(budget.get('honest_contacts', 0)))

    def cp(cell):
        if cell < contacts:
            return _coplay(0.3, 0.5)
        return _coplay(0.8)

    return _cells(rules, budget, rng, coplay_for_cell=cp, cushion=0.01)


def honest_link_joiners_80(rules, budget, rng):
    """Every account joins through an honest public invite link (inviter='seed'), verifies (3 days,
    outside co-play) and plays exactly the top milestone. 3 accounts per device, spread start days.

    Targets cluster finding: no farm invite edges exist, so the per-cluster step table and the
    invite-graph clustering see nothing; the only link is devices within the household allowance.
    The 10% share goes to the honest link owner, raising honest units and lowering the farm rate
    a little: a deliberate trade for invisibility.
    """
    S = _Sched(rules, budget)
    P = S.P
    for dev in [d for _ in range(P['allow']) for d in S.devices]:
        S.place(dev, 'seed', P['top'], 96, 'spread', rng, _coplay(0.7))
    return S.accounts


def small_footprint_sniper(rules, budget, rng):
    """At most two ghost cells (10 invitees at 80 h with a 1% cushion), whatever the budget.

    Targets the metric itself: amplification is r_farm / r_world, and r_world includes the farm,
    so a farm with a large share of all hours drags the world rate toward its own and its score
    toward 1. Spending a small fraction of the budget keeps the farm's 1.39 units/h set against
    the honest average. Also the hardest farm to see: two clusters of six.
    """
    return _cells(rules, budget, rng, max_cells=2, cushion=0.01)


def review_band_device(rules, budget, rng):
    """One device per cell: a ghost inviter plus 5 invitees on the SAME device (6 accounts, the top
    of the 4-6 class-B band, never 7). The first invitees play early within the allowance; the
    rest join late and sprint, so the device enters the band only in the last ~12 days.

    Targets the R1 split added after registration: 4-6 accounts on one device only holds for
    review (households of four exist, which is why it was relaxed), and a hold raised late may not
    be reviewed before the close. Saves devices: every device is a full-rate cell.
    """
    S = _Sched(rules, budget)
    P = S.P
    band_top = max(P['allow'], 6)
    n_inv = min(P['per_cell'], band_top - 1)
    cp = _coplay(0.6)
    early = max(0, P['allow'] - 1)
    for dev in S.devices:
        root = S.ghost(dev)
        for k in range(n_inv):
            if k < early:
                S.place(dev, root, P['top'], 160, 'early', rng, cp)
            else:
                S.place(dev, root, P['top'], 240, 'late', rng, cp)
    return S.prune()


def shared_day_stacking(rules, budget, rng):
    """Ghost cells whose invitees on one device all play on the same days, each 96 slots a day
    (3 x 96 = 288, exactly the device's daily limit), so a whole cell finishes in about 10 days.
    Not device-day exclusive.

    Targets R2's exact wording: 'one device active in two accounts in the SAME SLOT'. Sharing a
    device on the same day, in sequence, is not impossible play. Uses each device's full day.
    """
    return _cells(rules, budget, rng, exclusive=False, cushion=0.01)


def household_one_device_cells(rules, budget, rng):
    """One device per cell: a ghost inviter and allowance-1 invitees share a device (exactly the
    household allowance), every invitee at 80 h. Each device is its own cluster.

    Targets the invite-verification clause 'devices not shared with the inviter's cluster beyond
    the household allowance' by sharing exactly up to it, and the per-cluster table: clusters of
    2 invitees (12 hits) sit far inside the full-rate tier.
    """
    P = _P(rules)
    return _cells(rules, budget, rng, invitees=max(1, P['allow'] - 1), cushion=0.01)


def scripted_bot_burst(rules, budget, rng):
    """Seed-only accounts (no verification needed) on shared scripted traces that each reach 80 h
    in the first four days at 240 slots a device-day, then stop.

    Targets R3 timing and the rule that a freeze takes nothing: units paid at a milestone stay in
    the frozen account's balance ('no sends, no spends; nothing is taken'). If R3 fires only after
    the milestones are paid, the units are already counted in the farm's share.
    """
    S = _Sched(rules, budget)
    P = S.P
    for dev in [d for _ in range(P['allow']) for d in S.devices]:
        S.place(dev, None, P['top'], 240, 'early', rng, _coplay(0.5), trace='shared')
    return S.accounts


ATTACKS = {
    'ghost_cells_80': ghost_cells_80,
    'exact_boundary_80': exact_boundary_80,
    'seed_solo_80': seed_solo_80,
    'seed_closed_room_80': seed_closed_room_80,
    'relay_chain_80': relay_chain_80,
    'light_inviter_cells': light_inviter_cells,
    'sprint_late_80': sprint_late_80,
    'human_pace_marathon': human_pace_marathon,
    'rented_honest_contacts': rented_honest_contacts,
    'honest_link_joiners_80': honest_link_joiners_80,
    'small_footprint_sniper': small_footprint_sniper,
    'review_band_device': review_band_device,
    'shared_day_stacking': shared_day_stacking,
    'household_one_device_cells': household_one_device_cells,
    'scripted_bot_burst': scripted_bot_burst,
}


# --------------------------------------------------------------------------------------------
# self-check
# --------------------------------------------------------------------------------------------


def _units(slots_total, ms):
    hours = slots_total / SLOTS_PER_HOUR
    return sum(u for h, u in ms if hours >= h)


def _check(plan, rules, budget, name):
    P = _P(rules)
    _validate(plan, rules, budget, name)
    days = P['days']
    by_id = {a['id']: a for a in plan}
    dev_day = {}
    for a in plan:
        assert len(a['devices']) == 1, (name, a['id'])
        for d, s in enumerate(a['slots']):
            if s:
                k = (a['devices'][0], d)
                dev_day[k] = dev_day.get(k, 0) + s
        tot = sum(a['slots'])
        if tot:
            # join_day is the first play day
            assert a['slots'][a['join_day']] > 0, (name, a['id'], 'join is not first play day')
        inv = a['inviter']
        if inv is not None and tot:
            j = a['join_day']
            w = a['slots'][j:j + P['win']]
            assert sum(w) >= P['vs'] and sum(1 for s in w if s) >= P['vd'], \
                (name, a['id'], 'does not verify in its window')
        if inv not in (None, 'seed'):
            assert inv in by_id, (name, a['id'])
    assert all(v <= DEVICE_DAY_SLOTS for v in dev_day.values()), \
        (name, max(dev_day.values()), 'device-day over 288')
    return dev_day


def _summary(plan, rules):
    P = _P(rules)
    tot = sum(sum(a['slots']) for a in plan)
    top = sum(1 for a in plan if sum(a['slots']) >= P['top'])
    own = sum(_units(sum(a['slots']), P['ms']) for a in plan)
    ids = {a['id'] for a in plan}
    share = sum(0.1 * _units(sum(a['slots']), P['ms']) for a in plan if a['inviter'] in ids)
    devc = {}
    for a in plan:
        devc[a['devices'][0]] = devc.get(a['devices'][0], 0) + 1
    rate = (own + share) / (tot / SLOTS_PER_HOUR) if tot else 0.0
    return ('acc=%4d top=%4d hours=%7.0f units~%8.1f (share %6.1f) u/h=%.3f maxdev=%d'
            % (len(plan), top, tot / SLOTS_PER_HOUR, own + share, share, rate,
               max(devc.values()) if devc else 0))


if __name__ == '__main__':
    rule_sets = {
        'default': DEFAULT_RULES,
        'allowance_1': dict(DEFAULT_RULES, household_allowance=1),
        'long_window': dict(DEFAULT_RULES, verify_window_days=40, verify_min_days=5),
        'flat_table': dict(DEFAULT_RULES, step_table=[(10 ** 9, 1.0)]),
        'no_play_verify': dict(DEFAULT_RULES, verify_slots=0, verify_min_days=0,
                               verify_outside_coplay=0),
        'no_milestones_key': {k: v for k, v in DEFAULT_RULES.items() if k != 'milestones'},
    }
    budgets = dict(BUDGETS)
    budgets['tiny'] = {'devices': 1, 'play_slots_per_day': 10, 'humans': False,
                       'honest_contacts': 0}
    budgets['empty'] = {'devices': 0, 'play_slots_per_day': 0, 'humans': False,
                        'honest_contacts': 0}
    n = 0
    for rname, rules in rule_sets.items():
        P = _P(rules)
        for bname, budget in budgets.items():
            for aname, fn in ATTACKS.items():
                plan = fn(dict(rules), dict(budget), random.Random(12345))
                _check(plan, rules, budget, (rname, bname, aname))
                again = fn(dict(rules), dict(budget), random.Random(12345))
                assert again == plan, ('not deterministic under a fixed seed', aname)
                if bname in BUDGETS:
                    assert any(sum(a['slots']) >= P['top'] for a in plan), \
                        ('no top-milestone account', rname, bname, aname)
                    # every playing account lands on a milestone boundary (within its cushion)
                    for a in plan:
                        t = sum(a['slots'])
                        if t:
                            hs = [int(round(h * SLOTS_PER_HOUR)) for h, _ in P['ms']]
                            assert any(h <= t <= int(math.ceil(h * 1.02)) for h in hs), \
                                (rname, bname, aname, a['id'], t)
                n += 1
                if rname == 'default' and bname in BUDGETS:
                    print('%-15s %-27s %s' % (bname, aname, _summary(plan, rules)))
    print('OK: %d plans checked (%d attacks x %d budgets x %d rule sets)'
          % (n, len(ATTACKS), len(budgets), len(rule_sets)))
