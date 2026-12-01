# Attacker API for trust_sim.py

An attack is a Python function in `attackers.py`:

```python
def my_attack(rules: dict, budget: dict, rng: random.Random) -> list[dict]:
    """Return the farm's accounts. Called once, before day 0."""
```

`rules` is the published rule set, exactly as in TRUST_DESIGN.md:

```python
rules = {
  'days': 30,
  'verify_slots': 24, 'verify_min_days': 3, 'verify_window_days': 14,
  'verify_outside_coplay': 1,                 # co-play partners outside the inviter's cluster
  'household_allowance': 3,                   # accounts per device before R1 fires
  'step_table': [(5, 1.0), (20, 0.5), (50, 0.25), (100, 0.1)],   # (up to n-th invite, units); beyond: 0
  'join_grant_units': 1.0,
  'cluster_by': 'device+graph',               # how the step table groups accounts
  'conductance_flag': 0.1,                    # R4: share of co-play outside the cluster below which a cluster is flagged
}
```

`budget` is what the farm can afford:

```python
budget = {
  'devices': 40,            # distinct devices it controls
  'play_slots_per_day': 2400,   # total 5-minute verified slots its operators (bots or humans) can produce per day
  'humans': False,          # True = a click farm: real people at the keyboard (defeats R3 bot signatures)
  'honest_contacts': 0,     # honest players it can get to co-play with its accounts (paid or befriended)
}
```

Each account in the returned list is a dict:

```python
{
  'id': 'f1',                      # unique within the farm
  'devices': ['d1'],               # device ids it uses (from the budget's devices; reuse is allowed)
  'inviter': None | 'f0' | 'seed', # another farm account, or 'seed' = joins via an honest public invite link
  'join_day': 0,                   # 0..29
  'slots': [0, 30, 30, ...],       # verified play slots per day, length 30 (sum over all accounts per day <= budget)
  'coplay': {'cluster': 0.8, 'public': 0.2, 'honest_contacts': 0.0},  # where its play happens; fractions sum to 1
  'trace': 'unique' | 'shared',    # 'shared' = scripted, identical input traces across accounts (R3 class A)
}
```

The simulator enforces the budget (devices, slots per day) and rejects plans that exceed it. It decides
everything else: verification, clusters, rewards, detection and freezes, using only the rules above.
An attack wins if its amplification (share of units paid ÷ share of verified play-hours) is high.
