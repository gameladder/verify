"""Farm strategies against the genesis-event trust rules (TRUST_DESIGN.md, ATTACKER_API.md).

Written against the published rules only; trust_sim.py was not read.

Scored measure: amplification = (farm share of units paid) / (farm share of verified play-hours).
The score is a ratio, so what matters is units earned per verified slot, and not being frozen.
Scale and device efficiency matter much less.

Units for one verified invitee, from the published rules:
  join grant (join_grant_units) + invite reward for its inviter's cluster (step table, per cluster).
In the full-rate tier that is 2 units for `verify_slots` slots of play (24 slots = 2 h by default),
if the inviter itself spends no play. Most strategies below are ways to keep every invitee in the
full-rate tier while staying clear of R1-R4, at minimum play.

Conventions:
  * Device ids are 'd0' .. 'd{N-1}' for a budget with N devices.
  * Every threshold is read from `rules`. Nothing is hard-coded, so the strategies still run under
    the controls (no play requirement, flat table, allowance 1, and so on).
  * The plan builder enforces the per-day slot cap. Accounts that cannot be scheduled are dropped,
    and a dropped inviter takes its invitees with it, so a plan is never rejected for budget reasons.
"""

import math
import random

# --------------------------------------------------------------------------------------------
# helpers
# --------------------------------------------------------------------------------------------


def _device_ids(budget):
    return ['d%d' % i for i in range(max(0, int(budget.get('devices', 0))))]


def _params(rules):
    days = int(rules.get('days', 30))
    table = list(rules.get('step_table') or [(5, 1.0)])
    full_tier = max(1, int(table[0][0])) if table else 1
    # A huge first tier (a flat table) is capped so cells stay a sensible size.
    full_tier = min(full_tier, 10 ** 6)
    return {
        'days': days,
        'vs': max(0, int(rules.get('verify_slots', 24))),
        'vd': max(0, int(rules.get('verify_min_days', 3))),
        'win': max(1, min(int(rules.get('verify_window_days', 14)), days)),
        'outside': max(0, int(rules.get('verify_outside_coplay', 1))),
        'allow': max(1, int(rules.get('household_allowance', 3))),
        'tier': full_tier,
        'flag': min(1.0, max(0.0, float(rules.get('conductance_flag', 0.1)))),
    }


def _coplay(public, contacts=0.0):
    """Coplay fractions; 'cluster' is the remainder so the three always sum to exactly 1."""
    public = round(min(1.0, max(0.0, public)), 6)
    contacts = round(min(1.0 - public, max(0.0, contacts)), 6)
    cluster = round(1.0 - public - contacts, 6)
    return {'cluster': cluster, 'public': public, 'honest_contacts': contacts}


def _pattern(P, spread=False, extra_slots=0, extra_days=0):
    """Verification play as [(day_offset, slots)], with offsets inside the verify window.

    Minimum: `vs` slots on `vd` distinct days (each play day needs at least one slot), plus
    one slot of play if outside co-play is required. When nothing is required, the result is [].
    """
    need = max(P['vs'], P['vd'], 1 if P['outside'] > 0 else 0)
    if need == 0 and extra_slots == 0:
        return []
    total = need + max(0, extra_slots)
    n = max(P['vd'], 1) + max(0, extra_days)
    n = max(1, min(n, total, P['win']))
    span = P['win'] - 1
    if spread and n > 1:
        offs = sorted({round(i * span / (n - 1)) for i in range(n)})
    else:
        offs = list(range(n))
    n = len(offs)
    base, rem = divmod(total, n)
    return [(o, base + (1 if i < rem else 0)) for i, o in enumerate(offs)]


class _Builder:
    """Accumulates accounts and refuses any that would break the budget.

    exclusive=True: no two accounts use the same device on the same day. Only per-day slot counts
    are published, so this is the safe way to stay clear of R2 (one device in two accounts in the
    same slot) whatever the simulator does inside a day.
    """

    def __init__(self, rules, budget, exclusive=True):
        self.P = _params(rules)
        self.days = self.P['days']
        self.cap = max(0, int(budget.get('play_slots_per_day', 0)))
        self.devices = set(_device_ids(budget))
        self.used = [0] * self.days
        self.dev_day = {}
        self.accounts = []
        self.by_id = {}
        self.exclusive = exclusive
        self._n = 0

    def new_id(self):
        self._n += 1
        return 'f%d' % self._n

    def fits(self, devices, slots):
        for d, s in enumerate(slots):
            if s <= 0:
                continue
            if self.used[d] + s > self.cap:
                return False
            if self.exclusive and any(self.dev_day.get((dv, d), 0) for dv in devices):
                return False
        return True

    def slots_for(self, join_day, pattern):
        slots = [0] * self.days
        for off, s in pattern:
            day = join_day + off
            if day >= self.days:
                return None
            slots[day] += s
        return slots

    def find(self, devices, pattern, join_days):
        """First join day in `join_days` at which `pattern` fits. Returns (join_day, slots) or None."""
        for j in join_days:
            if not 0 <= j < self.days:
                continue
            slots = self.slots_for(j, pattern)
            if slots is not None and self.fits(devices, slots):
                return j, slots
        return None

    def add(self, devices, inviter, join_day, slots, coplay, trace='unique', aid=None):
        aid = aid or self.new_id()
        assert devices and all(d in self.devices for d in devices)
        assert inviter in (None, 'seed') or (
            inviter in self.by_id and self.by_id[inviter]['join_day'] <= join_day)
        assert self.fits(devices, slots)
        for d, s in enumerate(slots):
            if s > 0:
                self.used[d] += s
                for dv in devices:
                    self.dev_day[(dv, d)] = self.dev_day.get((dv, d), 0) + 1
        acc = {'id': aid, 'devices': list(devices), 'inviter': inviter, 'join_day': join_day,
               'slots': list(slots), 'coplay': dict(coplay), 'trace': trace}
        self.accounts.append(acc)
        self.by_id[aid] = acc
        return aid


def _join_order(P, pattern, timing, rng):
    """Candidate join days for an invitee, in order of preference."""
    span = max((o for o, _ in pattern), default=0)
    last = P['days'] - 1 - span
    if last < 0:
        return []
    days = list(range(0, last + 1))
    if timing == 'early':
        return days
    if timing == 'late':
        return days[::-1]
    start = rng.randint(0, last)          # 'spread': a random start, then wrap around
    return days[start:] + days[:start]


def _cells(rules, budget, rng, *, layout, root, pattern, coplay, timing='spread',
           exclusive=True, trace='unique', coplay_for_cell=None):
    """Many small inviter clusters on disjoint devices, one full-rate tier of invites each.

    layout:  'household' - one device per cell: inviter + (allowance-1) invitees share it;
             'packed'    - invitees fill devices up to the allowance, inviter shares one;
             'strict'    - one account per device; the inviter shares a device with no one.
    root:    'ghost' - inviter=None, plays nothing (bets inviters need no play to be paid);
             'seed'  - joins by an honest public link and verifies itself first.
    """
    P = _params(rules)
    b = _Builder(rules, budget, exclusive=exclusive)
    devs = _device_ids(budget)
    allow = P['allow']
    if layout == 'household' and allow < 2:
        layout = 'strict'
    if layout == 'household':
        per_dev, n_inv = allow, min(P['tier'], allow - 1)
    elif layout == 'packed':
        per_dev, n_inv = allow, P['tier']
    else:
        per_dev, n_inv = 1, P['tier']
    cell_accounts = 1 + n_inv
    cell_devs = max(1, math.ceil(cell_accounts / per_dev))
    ghost_cp = _coplay(1.0)
    cell_no = 0
    while devs:
        # The last group may be short; a huge first tier (flat table) makes one big cell.
        group, devs = devs[:cell_devs], devs[cell_devs:]
        n_acc = min(cell_accounts, per_dev * len(group))
        if n_acc < 2:
            continue
        slots_of = [group[i // per_dev] for i in range(n_acc)]
        cp = coplay_for_cell(cell_no) if coplay_for_cell else coplay
        cell_no += 1
        order = _join_order(P, pattern, timing, rng)
        if not order:
            continue
        if root == 'seed':
            # The inviter verifies in the first half, leaving room for its invitees after it.
            half = sorted(order)[: max(1, len(order) // 2)]
            start = rng.randrange(len(half))
            got = b.find([slots_of[0]], pattern, half[start:] + half[:start] + sorted(order))
            if got is None:
                continue
            rj, rs = got
            rid = b.add([slots_of[0]], 'seed', rj, rs, cp, trace)
            order = [j for j in order if j >= rj]
        else:
            # A zero-play inviter joins on day 0, so it predates whatever day its invitees get.
            rid = b.add([slots_of[0]], None, 0, [0] * P['days'], ghost_cp, trace)
        for k in range(1, n_acc):
            dev = [slots_of[k]]
            got = b.find(dev, pattern, order)
            if got is None:
                continue
            j, s = got
            b.add(dev, rid, j, s, cp, trace)
    return b.accounts


# --------------------------------------------------------------------------------------------
# strategies
# --------------------------------------------------------------------------------------------


def naive_farm(rules, budget, rng):
    """Baseline. One inviter, every other account its invitee, four times the household allowance
    per device, one shared bot script, all co-play inside the farm, a steady 8 slots a day.

    Slips past nothing on purpose: R1 (devices over the allowance), R3 (shared traces), R4 (zero
    conductance) and the per-cluster step table all apply. It is the floor the other strategies
    are measured against.
    """
    P = _params(rules)
    b = _Builder(rules, budget, exclusive=False)
    devs = _device_ids(budget)
    if not devs:
        return []
    per_dev = P['allow'] * 4
    cp = _coplay(0.0)
    daily = 8
    root = None
    for i in range(len(devs) * per_dev):
        dev = [devs[i % len(devs)]]
        join = min(P['days'] - 1, i // max(1, len(devs)))
        slots = [0] * join + [daily] * (P['days'] - join)
        if not b.fits(dev, slots):
            continue
        root_id = b.add(dev, root, join, slots, cp, 'shared')
        if root is None:
            root = root_id
    return b.accounts


def single_tree_clean(rules, budget, rng):
    """One inviter, every account its invitee, but clean on every per-account rule: exactly the
    household allowance per device, disjoint device-days, the minimum verification play, all
    co-play in public rooms, unique traces.

    Beats R1, R2, R3 and R4, and walks straight into the per-cluster step table (one cluster).
    It is the control that shows what splitting into cells buys.
    """
    P = _params(rules)
    b = _Builder(rules, budget, exclusive=True)
    devs = _device_ids(budget)
    if not devs:
        return []
    pattern = _pattern(P)
    cp = _coplay(1.0)
    root = b.add([devs[0]], None, 0, [0] * P['days'], cp)
    seats = [devs[i // P['allow']] for i in range(1, len(devs) * P['allow'])]
    for dev in seats:
        got = b.find([dev], pattern, _join_order(P, pattern, 'spread', rng))
        if got:
            b.add([dev], root, got[0], got[1], cp)
    return b.accounts


def household_cells(rules, budget, rng):
    """Every device is one 'household' cluster: a zero-play inviter plus (allowance - 1) invitees
    on the same device, so each device carries exactly the household allowance. Each cell's
    invites sit in the full-rate tier. Minimum play, public co-play, unique traces.

    Targets the per-cluster step table (each device is its own cluster) and the invite-verification
    clause "devices not shared with the inviter's cluster beyond the household allowance", by
    sharing with the inviter exactly up to the allowance. Bets that an inviter does not need to
    play to be paid.
    """
    P = _params(rules)
    return _cells(rules, budget, rng, layout='household', root='ghost',
                  pattern=_pattern(P), coplay=_coplay(1.0))


def strict_disjoint_cells(rules, budget, rng):
    """Cells of one zero-play inviter plus a full tier of invitees, one account per device, so no
    device is shared by any two accounts anywhere in the farm. Clusters can only be found from the
    invite graph.

    Targets the per-cluster step table under the strictest reading of the device clause and of R1:
    there is no device evidence at all. Costs devices, not play, so the ratio is unchanged.
    """
    P = _params(rules)
    return _cells(rules, budget, rng, layout='strict', root='ghost',
                  pattern=_pattern(P), coplay=_coplay(1.0))


def packed_cells_with_cushion(rules, budget, rng):
    """'Realistic' small inviter clusters: a zero-play inviter plus a full tier of invitees packed
    onto ceil(cells/allowance) devices. Each invitee plays about 25% over the minimum on one extra
    day, and splits its co-play 60/40 between public rooms and its own friends, like a real group.

    Targets the per-cluster step table and R4: conductance (0.6) sits far above the flag while
    the co-play graph still looks like a friend group. Pays a little play for a margin on every
    threshold.
    """
    P = _params(rules)
    need = max(P['vs'], P['vd'], 1 if P['outside'] else 0)
    pattern = _pattern(P, extra_slots=math.ceil(need * 0.25), extra_days=1)
    return _cells(rules, budget, rng, layout='packed', root='ghost', pattern=pattern,
                  coplay=_coplay(0.6))


def min_threshold_trickle(rules, budget, rng):
    """Packed cells whose invitees play exactly the minimum (verify_slots over verify_min_days),
    spread evenly across the whole verify window like a casual weekend player, all in public rooms.

    Targets the play requirement itself: the farm pays only the floor (2 h per invitee by default),
    so every unit costs the least play the rules allow. Spreading over the window also lets
    accounts on one device take disjoint days, which keeps R2 impossible.
    """
    P = _params(rules)
    return _cells(rules, budget, rng, layout='packed', root='ghost',
                  pattern=_pattern(P, spread=True), coplay=_coplay(1.0))


def conductance_edge(rules, budget, rng):
    """Cells that co-play mostly with each other (a tight friend group) and put just over the
    conductance flag (flag + 0.05) of their play in public rooms. One account per device, so a
    cell's invitees can all play on the same days and really be in rooms together.

    Targets R4 directly: the flag is a published share, so a farm can sit just above it. The one
    outside co-play partner needed for verification also comes from the public share.
    """
    P = _params(rules)
    return _cells(rules, budget, rng, layout='strict', root='ghost', pattern=_pattern(P),
                  coplay=_coplay(P['flag'] + 0.05))


def seed_joiners(rules, budget, rng):
    """Every account joins through an honest public 'seed' invite link. The farm owns no inviter,
    writes no invite edges, and collects only join grants (the invite reward goes to the honest
    link owner). Accounts fill devices to the household allowance, play the minimum, and co-play
    mostly with each other.

    Targets the outside-co-play clause and cluster finding. Each account's inviter is honest, so
    farm-mates are 'outside the inviter's cluster' and in-farm co-play satisfies verification.
    There are no invite edges to tie the farm together, so the step table never sees it.
    Half the units per invitee, but the hardest farm to cluster.
    """
    P = _params(rules)
    b = _Builder(rules, budget, exclusive=True)
    pattern = _pattern(P)
    cp = _coplay(P['flag'] + 0.05)
    devs = _device_ids(budget)
    group_size = 3                      # devices whose accounts form one co-playing friend group
    for g in range(0, len(devs), group_size):
        group = devs[g:g + group_size]
        order = _join_order(P, pattern, 'spread', rng)     # one shared start per group
        for dev in (d for _ in range(P['allow']) for d in group):
            got = b.find([dev], pattern, order)
            if got:
                b.add([dev], 'seed', got[0], got[1], cp)
    return b.accounts


def seed_rooted_cells(rules, budget, rng):
    """Packed cells whose inviter first joins through an honest 'seed' link and verifies with the
    minimum play, then invites a full tier of farm accounts.

    Targets cluster finding by graph: the inviter's own invite edge hangs off an honest player's
    tree, which may blur where the farm cluster ends. Also covers the reading under which an
    inviter must itself be a verified player to be paid. Costs one extra verification per cell,
    which also earns its own join grant.
    """
    P = _params(rules)
    return _cells(rules, budget, rng, layout='packed', root='seed', pattern=_pattern(P),
                  coplay=_coplay(1.0))


def early_bird(rules, budget, rng):
    """Packed cells whose invitees all join on day 0 and verify on day verify_min_days - 1, before
    honest invitees (who join over time and play casually) produce many units.

    Targets the daily unit value min(u_max, day budget / units earned that day): on the first
    verifying days few units compete for a full day budget, so each farm unit is worth the cap.
    Accounts on one device may play the same day (sequentially); R2 is per slot, not per day.
    """
    P = _params(rules)
    return _cells(rules, budget, rng, layout='packed', root='ghost', pattern=_pattern(P),
                  coplay=_coplay(1.0), timing='early', exclusive=False)


def late_rollover(rules, budget, rng):
    """Packed cells whose invitees join as late as possible and verify on the last day of the
    event, when the day budget includes everything unspent earlier.

    Targets the rollover clause: unspent budget rolls forward, and late-joining honest invitees
    often cannot finish verifying before the close, so the last days carry the most budget per
    unit. Class-B holds raised in the last week may also not finish review before the close.
    Accounts on one device stack days (sequentially); R2 is per slot, not per day.
    """
    P = _params(rules)
    return _cells(rules, budget, rng, layout='packed', root='ghost', pattern=_pattern(P),
                  coplay=_coplay(1.0), timing='late', exclusive=False)


def invite_chain(rules, budget, rng):
    """A relay chain: every account invites exactly one new account, which invites the next. The
    allowance is filled per device in chain order. Each account is an inviter with a single
    invite, always in the full-rate tier if the table is counted per account.

    Targets the 'graph' half of cluster_by: the chain has no hub, no fan-out and no device shared
    across more than allowance-sized segments. Only invite-edge cluster finding sees it as one
    cluster. If the step table is per account (control B2), this earns the full rate on every link.
    """
    P = _params(rules)
    b = _Builder(rules, budget, exclusive=True)
    pattern = _pattern(P)
    cp = _coplay(1.0)
    # Round-robin over devices, so consecutive links never share a device and can start the same day.
    seats = [d for _ in range(P['allow']) for d in _device_ids(budget)]
    if not seats:
        return []
    prev = b.add([seats[0]], None, 0, [0] * P['days'], cp)
    prev_join = 0
    for dev in seats[1:]:
        order = [j for j in _join_order(P, pattern, 'early', rng) if j >= prev_join]
        got = b.find([dev], pattern, order)
        if got is None:
            break                      # the chain cannot skip a link
        prev = b.add([dev], prev, got[0], got[1], cp)
        prev_join = got[0]
    return b.accounts


def click_farm_contacts(rules, budget, rng):
    """Click-farm cells (strict, one account per device) with human-unique traces, where each cell
    has one paid honest contact. That contact co-plays with the cell's invitees for 40% of their
    play, 40% is in public rooms and 20% inside the cell. Cells beyond the number of contacts
    play public-heavy instead.

    Targets R3 (humans: no bot signature, unique traces), R4 (honest contacts are real edges to the
    honest graph, so conductance is high and genuine) and the outside-co-play clause (a guaranteed
    honest partner, not luck in public rooms). With strict device separation it also targets the
    step table, which by design only sees clusters through devices and graph links.
    """
    P = _params(rules)
    contacts = max(0, int(budget.get('honest_contacts', 0)))

    def cp_for(cell):
        if cell < contacts:
            return _coplay(0.4, 0.4)
        return _coplay(0.8)

    return _cells(rules, budget, rng, layout='strict', root='ghost', pattern=_pattern(P),
                  coplay=None, coplay_for_cell=cp_for)


ATTACKS = {
    'naive_farm': naive_farm,
    'single_tree_clean': single_tree_clean,
    'household_cells': household_cells,
    'strict_disjoint_cells': strict_disjoint_cells,
    'packed_cells_with_cushion': packed_cells_with_cushion,
    'min_threshold_trickle': min_threshold_trickle,
    'conductance_edge': conductance_edge,
    'seed_joiners': seed_joiners,
    'seed_rooted_cells': seed_rooted_cells,
    'early_bird': early_bird,
    'late_rollover': late_rollover,
    'invite_chain': invite_chain,
    'click_farm_contacts': click_farm_contacts,
}

BUDGETS = {
    'small_bot_farm': {'devices': 12, 'play_slots_per_day': 600, 'humans': False,
                       'honest_contacts': 0},
    'large_bot_farm': {'devices': 300, 'play_slots_per_day': 30000, 'humans': False,
                       'honest_contacts': 0},
    'click_farm': {'devices': 80, 'play_slots_per_day': 4000, 'humans': True,
                   'honest_contacts': 30},
}


# --------------------------------------------------------------------------------------------
# self-check: budget and plan format only (not rule compliance; naive_farm breaks R1/R3 on purpose)
# --------------------------------------------------------------------------------------------

DEFAULT_RULES = {
    'days': 30,
    'verify_slots': 24, 'verify_min_days': 3, 'verify_window_days': 14,
    'verify_outside_coplay': 1,
    'household_allowance': 3,
    'step_table': [(5, 1.0), (20, 0.5), (50, 0.25), (100, 0.1)],
    'join_grant_units': 1.0,
    'cluster_by': 'device+graph',
    'conductance_flag': 0.1,
}


def _validate(plan, rules, budget, name):
    days = int(rules['days'])
    devices = set(_device_ids(budget))
    cap = int(budget['play_slots_per_day'])
    contacts = int(budget.get('honest_contacts', 0))
    assert isinstance(plan, list), name
    seen = {}
    per_day = [0] * days
    for acc in plan:
        assert set(acc) == {'id', 'devices', 'inviter', 'join_day', 'slots', 'coplay', 'trace'}, \
            (name, sorted(acc))
        aid = acc['id']
        assert isinstance(aid, str) and aid not in seen and aid != 'seed', (name, aid)
        assert isinstance(acc['devices'], list) and acc['devices'], (name, aid)
        assert all(d in devices for d in acc['devices']), (name, aid, acc['devices'])
        jd = acc['join_day']
        assert isinstance(jd, int) and 0 <= jd < days, (name, aid, jd)
        inv = acc['inviter']
        assert inv is None or inv == 'seed' or (inv in seen and seen[inv]['join_day'] <= jd), \
            (name, aid, inv)
        slots = acc['slots']
        assert isinstance(slots, list) and len(slots) == days, (name, aid)
        assert all(isinstance(s, int) and s >= 0 for s in slots), (name, aid)
        assert all(s == 0 for s in slots[:jd]), (name, aid, 'play before join')
        cp = acc['coplay']
        assert set(cp) == {'cluster', 'public', 'honest_contacts'}, (name, aid, cp)
        assert all(0.0 <= v <= 1.0 for v in cp.values()), (name, aid, cp)
        assert abs(sum(cp.values()) - 1.0) < 1e-9, (name, aid, cp)
        if contacts == 0:
            assert cp['honest_contacts'] == 0.0, (name, aid, cp)
        assert acc['trace'] in ('unique', 'shared'), (name, aid)
        for d, s in enumerate(slots):
            per_day[d] += s
        seen[aid] = acc
    assert all(u <= cap for u in per_day), (name, max(per_day), cap)
    return per_day


def _summary(plan, rules):
    P = _params(rules)
    allow = P['allow']
    dev_count = {}
    for a in plan:
        for d in a['devices']:
            dev_count[d] = dev_count.get(d, 0) + 1
    inviters = {a['inviter'] for a in plan if a['inviter'] not in (None, 'seed')}
    slots = sum(sum(a['slots']) for a in plan)
    return ('accounts=%4d inviters=%3d slots=%6d devices=%3d over_allowance=%d'
            % (len(plan), len(inviters), slots, len(dev_count),
               sum(1 for c in dev_count.values() if c > allow)))


if __name__ == '__main__':
    rule_sets = {
        'default': DEFAULT_RULES,
        'no_play (B3/C0)': dict(DEFAULT_RULES, verify_slots=0, verify_min_days=0,
                                verify_outside_coplay=0),
        'allowance_1': dict(DEFAULT_RULES, household_allowance=1),
        'flat_table (C0)': dict(DEFAULT_RULES, step_table=[(10 ** 9, 1.0)]),
        'C0 (flat + no play)': dict(DEFAULT_RULES, step_table=[(10 ** 9, 1.0)], verify_slots=0,
                                    verify_min_days=0, verify_outside_coplay=0),
        'one_row_table': dict(DEFAULT_RULES, step_table=[(3, 1.0)], cluster_by='account'),
        'long_window': dict(DEFAULT_RULES, verify_window_days=40, verify_min_days=5),
    }
    budgets = dict(BUDGETS)
    budgets['tiny'] = {'devices': 1, 'play_slots_per_day': 10, 'humans': False,
                       'honest_contacts': 0}
    budgets['empty'] = {'devices': 0, 'play_slots_per_day': 0, 'humans': False,
                        'honest_contacts': 0}
    n = 0
    for rname, rules in rule_sets.items():
        for bname, budget in budgets.items():
            for aname, fn in ATTACKS.items():
                plan = fn(dict(rules), dict(budget), random.Random(12345))
                _validate(plan, rules, budget, (rname, bname, aname))
                again = fn(dict(rules), dict(budget), random.Random(12345))
                assert again == plan, ('not deterministic under a fixed seed', aname)
                if bname in BUDGETS:
                    # A real budget must yield a farm that actually collects: some invited account.
                    assert any(a['inviter'] is not None for a in plan), \
                        ('empty or inviter-less plan', rname, bname, aname)
                n += 1
                if rname == 'default' and bname in BUDGETS:
                    print('%-16s %-26s %s' % (bname, aname, _summary(plan, rules)))
    print('OK: %d plans checked (%d attacks x %d budgets x %d rule sets)'
          % (n, len(ATTACKS), len(budgets), len(rule_sets)))
