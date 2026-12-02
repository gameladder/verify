"""Bits supply model, v2 (after the 2026-12-01 economist review of cap_sim.py).

Monthly steps, 20 years. Genesis 25T: 20T free, 5T reserve. CAP = 30T on outstanding supply.
  fresh mint   a fixed schedule (5T over the first 6 years, 69.4B a month); never above the cap
               (protocol rule). v2.2 (2026-12-01): NO BURNS, EVER (bitblock dcd1a5e), so the
               default `burn` is 0 and nothing is re-minted. The gates below were not changed.
               (v2.1 and v2 modelled a quarter of every fee burned and re-minted one-for-one;
               pass `burn=0.25` and `schedule=REMINT` to rerun that withdrawn design.)
  trading fees fee x vol x free Bits per month; a share `burn` is burned (0 today), the rest goes to the reserve
  reserve      pays rewards: last month's fee inflow + gain x (gap to 20% of supply); never < 0
  supporters   SUPERSEDED: `donate` models an earlier design in which supporter gifts were burned (half
               lowering the cap). Gifts now go to a separate account and do not change supply.
  giveaway     an outside drain on the reserve, `extra_pay` of supply a year from year 5

PRE-REGISTERED GATES (written before any v2 run; a design passes only if all hold):
  G1  supply never above the (possibly falling) cap, any month
  G2  every year after the cap is reached (months 73-240), annual supply growth <= +0.1%;
      shrinking is allowed (supporter burns are meant to shrink supply)
  G3  from month 13 to month 240, the reserve stays within 15-25% of supply
  G4  before the cap, no 12 months mint more than 1.25T (a quarter of the headroom)
BAD DESIGNS THAT MUST FAIL (if any passes, the gates have no power):
  B1  all 5T headroom minted in month 1               -> G4
  B2  an extra 1%/yr mint past the cap                 -> G1
  B3  a 3%/yr giveaway from the reserve                -> G3
  B4  a 10%-of-supply reserve drain in month 61        -> G3
"""
import json

CAP = 30e12


REMINT = lambda t, room, burned_prev: (5e12 / 72 if t < 72 else 0.0) + burned_prev  # withdrawn design


def run(months=240, fee=lambda t: 0.02, vol=0.10, burn=0.0, gain=1 / 6, donate=0.0,
        extra_pay=lambda t: 0.0, extra_mint=lambda t: 0.0, enforce_cap=True,
        schedule=lambda t, room, burned_prev: 5e12 / 72 if t < 72 else 0.0,
        drain=lambda t: 0.0):
    S, R = 25e12, 5e12
    F = S - R
    cap = CAP
    inflow_prev = fee(0) * vol * F * (1 - burn)
    burned_prev = 0.0
    out = []
    for t in range(months):
        S_prev = S
        # supporters
        given = donate / 12 * F
        F -= given
        S -= given
        cap -= given / 2
        ev = min(given / 2, max(0.0, cap - S))
        F += ev
        S += ev
        # fresh mint
        room = max(0.0, cap - S)
        mint = schedule(t, room, burned_prev) + extra_mint(t) * S
        if enforce_cap:
            mint = min(mint, room)
        F += mint
        S += mint
        # fees
        fees = fee(t) * vol * F
        burned = burn * fees
        F -= fees
        S -= burned
        R += fees - burned
        # reserve payouts, plus outside drains
        pay = max(0.0, inflow_prev + gain * (R - 0.20 * S)) + extra_pay(t) * S + drain(t) * S
        pay = min(pay, R)
        R -= pay
        F += pay
        inflow_prev = fees - burned
        burned_prev = burned
        out.append({'m': t + 1, 'S': S, 'cap': cap, 'R': R, 'reserve': R / S, 'minted': mint,
                    'burned': burned, 'rewards': pay})
    return out


def verdict(r):
    g1 = all(p['S'] <= p['cap'] * (1 + 1e-9) for p in r)
    years = [r[i]['S'] / r[i - 12]['S'] - 1 for i in range(83, len(r), 12)]  # each year after month 72
    g2 = all(y <= 0.001 for y in years)
    res = [p['reserve'] for p in r[12:]]
    g3 = min(res) >= 0.15 and max(res) <= 0.25
    pre = [sum(p['minted'] for p in r[i:i + 12]) for i in range(0, 72 - 11)]
    g4 = max(pre) <= 1.25e12
    return {'pass': g1 and g2 and g3 and g4, 'G1': g1, 'G2': g2, 'G3': g3, 'G4': g4,
            'reserve_min': round(min(res) * 100, 1), 'reserve_max': round(max(res) * 100, 1),
            'max_year_growth_after_cap': round(max(years) * 100, 3),
            'min_year_growth_after_cap': round(min(years) * 100, 3),
            'supply_end_T': round(r[-1]['S'] / 1e12, 2), 'cap_end_T': round(r[-1]['cap'] / 1e12, 2),
            'max_12mo_mint_T': round(max(pre) / 1e12, 2)}


GOOD = {
    'as designed': {},
    'fees x2 from year 3': {'fee': lambda t: 0.04 if t >= 24 else 0.02},
    'SUPERSEDED a quarter of every fee burned and re-minted (withdrawn 2026-12-01)': {'burn': 0.25, 'schedule': REMINT},
    'giveaway 1.5%/yr from the reserve, from year 5': {'extra_pay': lambda t: 0.015 / 12 if t >= 60 else 0.0},
    # SUPERSEDED (2026-12-01): an earlier design burned supporter gifts. Gifts now go to a separate supporter
    # account and do not change supply; these three runs are kept only as a record of that earlier design.
    'SUPERSEDED burn-based supporter gifts 0.2%/yr': {'donate': 0.002},
    'SUPERSEDED burn-based supporter gifts 1%/yr': {'donate': 0.01},
    'SUPERSEDED burn-based supporter gifts 3%/yr': {'donate': 0.03},
}
BAD = {
    'B1 all headroom in month 1': {'schedule': lambda t, room, b: room},
    'B2 extra 1%/yr mint past the cap': {'extra_mint': lambda t: 0.01 / 12 if t >= 60 else 0.0, 'enforce_cap': False},
    'B3 3%/yr giveaway from year 5': {'extra_pay': lambda t: 0.03 / 12 if t >= 60 else 0.0},
    'B4 10% reserve drain in month 61': {'drain': lambda t: 0.10 if t == 60 else 0.0},
}


def max_giveaway(vol):
    lo, hi = 0.0, 0.05
    for _ in range(30):
        mid = (lo + hi) / 2
        if verdict(run(vol=vol, extra_pay=lambda t, m=mid: m / 12 if t >= 60 else 0.0))['pass']:
            lo = mid
        else:
            hi = mid
    return lo


if __name__ == '__main__':
    results = {'good': {}, 'bad': {}, 'volume': {}}
    for k, kw in GOOD.items():
        results['good'][k] = verdict(run(**kw))
        print('GOOD', k, results['good'][k])
    for k, kw in BAD.items():
        results['bad'][k] = verdict(run(**kw))
        print('BAD ', k, results['bad'][k])
    for v in (0.05, 0.10, 0.20):
        base = verdict(run(vol=v))
        results['volume'][str(v)] = {'baseline_pass': base['pass'], 'max_giveaway_pct_per_year': round(max_giveaway(v) * 100, 2)}
        print('VOL', v, results['volume'][str(v)])
    json.dump(results, open('cap_sim2.json', 'w'), indent=1)
