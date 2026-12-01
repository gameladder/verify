# Genesis rules, round 2 (published for red team round 2)

Everything in TRUST_DESIGN.md still applies (verification, R1–R5, freezes and holds, the R1 split: review at
4–6 accounts per device, freeze at 7+), **except how rewards are paid**:

- **Milestones.** An account earns units when its cumulative verified play since joining reaches each milestone.
  The ladder is steep: later hours pay more.

  | Cumulative verified hours | Units on reaching it |
  | --- | --- |
  | 2 | 0.5 |
  | 5 | 1.5 |
  | 10 | 4 |
  | 20 | 10 |
  | 40 | 25 |
  | 80 | 60 |

  The first milestone also requires invite verification as before (3 distinct days, co-play with a player outside the
  inviter's cluster). Seeds, accounts that join with no inviter, are verified at day 0.
- **Inviter share.** When an account reaches a milestone, its **direct** inviter earns 10% of that milestone's units,
  multiplied by the step table, counted per inviter cluster: one "invite" per 6 milestone hits. Only if the inviter is itself
  a verified, unfrozen account. No chains: the inviter's inviter earns nothing.
- **Value.** A flat value per unit; if the total would pass 20T, everything is scaled down pro rata at the close.
  Timing does not change the value of a unit.
- The rules dict passed to attacks has `'mechanism': 'milestones'` and
  `'milestones': [(2, 0.5), (5, 1.5), (10, 4.0), (20, 10.0), (40, 25.0), (80, 60.0)]`, plus the keys in ATTACKER_API.md.

Score: amplification, the farm's share of units paid divided by its share of verified play-hours. The gate is ≤ 1.0.
