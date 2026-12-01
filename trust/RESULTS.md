# Results, run 1 and run 2 (2026-12-01)

Seed 7. Honest world: 6,232 players, 65,855 verified play-hours over the 30 days. 13 attacks written blind by a separate
agent (`attackers.py`), 3 budgets. Raw output: `run1.txt`, `run2.txt`.

## Controls behaved

- C0 (equal reward per invite, sign-up only, no detection): every zero-play attack gets unbounded
  amplification (`inf`). Prediction 1 holds; the attackers are strong enough for the rest to count.
- B2 and B3 fail G1, as registered (predictions 2 and B3).
- The naive farm (shared devices and scripts) is caught completely: 0 units in every budget.

## The registered design fails G1, for a structural reason

Amplification with the invite-based reward, across all 12 non-naive attacks and all budgets: **3.4–38×**
(the gate is ≤ 1.0). **Prediction 3 (0.6–1.0) is refuted.**

The cause:
- An honest player spends **19 verified hours per reward unit**, because most honest play never earns a
  genesis reward: only invites pay.
- A farm spends 2 hours per invited account and collects 2 units (join grant + invite reward), about
  **1 hour per unit**.

No detection rule in the design changes that ratio, because the farms that win share no devices, run unique
traces and co-play in public.

## A reward rule that passes: pay per verified play hour

The variant **PLAY** pays the genesis pool for verified play hours (from the verification day on), and an inviter
earns 10% of its invitees' hours. Amplification:

| Budget | Attacks ≤ 1.0 | Over 1.0 |
| --- | --- | --- |
| Small bot farm | 10 of 12 | early_bird 1.49, invite_chain 1.28 |
| Large bot farm | 12 of 12 (0.15–0.97) | none |
| Click farm (humans) | 2 of 12 | 1.02–1.39 |

The exceptions:
- **early_bird:** the fixed daily budget makes early hours worth more while few players have joined. Fix: a
  published flat rate per hour, with the total capped at 20T.
- **invite_chain:** the 10% invite share stacks along a chain. Tune the share, or fund invite bonuses from a
  fixed slice.
- **Click farms near 1.0:** real people doing real hours, paid like real players. Prediction 4 holds; this is the
  residual, and the reason payouts stay manual.

## Honest players

| Rule | Frozen (class A) | Held for review (class B) |
| --- | --- | --- |
| R1 as registered (freeze above 3 accounts per device) | **0.32% (fails G2)** | |
| R1 split (review 4–6, freeze at 7+) | 0% | 0.61% (passes G3) |

## Known measurement fault

**M5 (share a farm can send) is computed wrongly under PLAY**: it derives a unit value from the invite count. It
reads about 1.0 and is not reported. Fix before the next run.

## Design gaps the attacker agent found

- The design never says an inviter must itself be a verified player. Zero-play inviters were paid.
- What happens on the last day.
- How R2 places slots within a day.
- How many accounts one honest contact can co-play with.
- Accounts with no device certificate.

## Run 3: Gameladder's milestone rule (2026-12-01, after run 2)

Gameladder's proposal: track invites; pay mostly for **milestones** each player reaches, and pay the inviter a small
share when its invitee reaches one. Tested with the same 13 blind attacks and 3 budgets (39 runs):

| Milestone ladder (cumulative verified hours : units) | Passing G1 (≤ 1.0) | Worst amplification |
| --- | --- | --- |
| Linear: 2:2, 5:3, 10:5, 20:10, 40:20 (units = hours since the last milestone) | 9 of 39 | 1.53 |
| Steeper A: 2:0.5, 5:1.5, 10:4, 20:10, 40:25, 80:60 | 39 of 39 | 0.55 |
| Steeper B, denser: 10 milestones from 2 h to 80 h | 39 of 39 | 0.38 |

- **Why linear fails:** honest players lose the hours between milestones; farms stop exactly on them.
- **Why steeper works:** each later hour pays more, which favours long play over many thin accounts.

**Not yet valid:** these attacks were written against the invite rules. A second blind red-team round with the
milestone rules published is required before this counts.

## Round 2 (2026-12-01): a new blind red team against the steep milestone ladder

15 new strategies (`attackers_r2.py`), written by a separate agent from RULES_R2.md alone. Output: `run4.txt`.

**The steep ladder is beaten.** Only 14 of 45 runs pass G1:
- click farms reach **2.1–2.4×**;
- a small bot farm reaches **1.6×**;
- none of the winning accounts were caught.

The winning move was predicted: drive a few accounts straight to the 80-hour milestone, where each hour pays most.
Honest players are spread across all levels, and most never get there.

**Lesson:** any reward that is not proportional to hours gives farms a stopping point honest players do not use.
A flat ladder rewards stopping exactly on a milestone; a steep one rewards rushing to the top.

## Pay per hour, round 1 and round 2 together (84 runs)

| Rule | Pass G1 | Worst | Output |
| --- | --- | --- | --- |
| Per hour, fixed budget each day | 63 / 84 | 1.49 (joining early), 1.39 (invite chain) | `run5.txt` |
| **Per hour, one flat value for the whole event**, inviter +10% | 57 / 84 | **1.12** | `run6.txt` |
| Flat, inviter +5% | 57 / 84 | 1.08 | `run6.txt` |
| Flat, no invite share | 57 / 84 | 1.05 | `run6.txt` |

Under the flat rule no attack exceeds 1.12, and none exceeds 1.05 without the invite share. The remaining few
percent come from honest players who never reach verification: their hours count in the denominator and are
never paid, while a farm always verifies. G1 is strictly not met; the margin is small and structural.

The milestone experience can sit on top of the flat rule without changing this: Bits build up per hour and are
handed out at milestone checkpoints, with a final settlement at the close.
