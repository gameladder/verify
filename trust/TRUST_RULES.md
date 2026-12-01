# Gameladder trust rules

These are the public rules that decide who counts as a real player, how genesis Bits are earned, what an
account can do at each level of trust, and what happens when someone breaks the rules. The simulations in
this folder test them against fake-account farms; the results are in `RESULTS.md`.

## Two kinds of verification

- **Player verification** (the genesis event): is this a real new player? Automatic, based on play.
- **Payout verification** (exchanging Bits for money, developers only): Gameladder approves each account by hand
  at first, and will ask for less identity data as the trust system proves itself.

Trust comes from how an account plays, which devices it uses, and how it connects to other players. **It
never comes from age.** The chain records a trust tier, never an age or any personal data.

## Genesis: Bits for verified play

The genesis event lasts 30 days and is open to anyone 13 or over; no purchase is required.

- **Every verified hour earns the same.** One flat value per hour for the whole event; joining early or late does not
  change it.
- **Handed out at milestones:** Bits build up as you play and are handed out when you reach 2, 5, 10, 20, 40 and 80 hours,
  with a final settlement of any remaining hours at the close.
- **Verified play** is time with real input in a game. One person counts in one place at a time, and winning runs are
  replayed on our servers.
- **The first milestone** also needs play on 3 different days, and playing with someone outside the inviter's own group
  of accounts.
- **Inviters** earn 5% of their direct invitees' verified hours, only if the inviter is a verified player too. Invites never
  pay along a chain.
- **The total is 20T Bits.** If verified hours would pay out more, every hour is scaled down equally at the close. Bits not
  paid out are never created.

Why this rule: `RESULTS.md` tests three reward rules against 28 attack strategies written independently over two rounds.
- A reward per invite let fake-account farms take 3 to 38 times their fair share.
- Milestones that paid more per hour at higher levels were beaten by farms rushing to the top.
- A flat value per hour held every attack to within about 10% of an honest player's rate.

## Trust tiers

| Tier | Reached by | Can send Bits |
| --- | --- | --- |
| New | joining | no (can spend) |
| Player | the first milestone | to mutual friends; during the genesis event about 1% of earned Bits a week |
| Trusted | sustained play over 30+ days with many different players, no open flags | to anyone, within a higher limit |
| Payout-approved | Gameladder's approval | payouts open (developers) |

## Rules and what happens when they are broken

| Rule | Examples |
| --- | --- |
| R1 Multiple accounts | several accounts on one device beyond a household (up to 3 is normal; 4–6 is reviewed by a person; more is frozen) |
| R2 Impossible play | one device playing in two places at once |
| R3 Scripted play | bots, identical input across accounts |
| R4 Invite farms | groups of accounts that only ever play with each other |
| R5 Reselling | selling Bits, accounts or cheats for money |

- **Clear-cut evidence** freezes the account automatically.
- **Statistical evidence** holds the account while a person reviews it, within 7 days.
- **A frozen account** cannot send or spend. Its Bits are not taken.
- **Every freeze can be appealed to a person** within 14 days.
- **A held account can clear itself** by taking a verification step it agrees to at the time: a passkey sign-in, a short
  live play session, or an identity check. Declining is allowed; the account stays held.

## The public ban list

Every frozen account is listed with:
- its anonymous account id (never a handle or display name), the date and the rule broken;
- public evidence for that account only (the play and graph excerpts that show the violation, trace hashes);
- a hash of any private evidence;
- its appeal status.

**Accounts of players under 18** are listed with a pseudonymous id and evidence hashes only, with no excerpts.

Private signals (device and telemetry data) are never published, only their hash, so they can be checked later
without being exposed. Evidence hashes are anchored on the Gameladder chain.

## What we publish about who plays with whom

- **The transfer graph** is on the chain already.
- **Who played with whom and who invited whom are not published edge by edge,** because that would map the friendships
  of a 13+ community. Instead, each week we publish:
  - a commitment to those graphs, anchored on the chain, so they cannot be changed afterwards;
  - aggregate figures in the weekly trust report.
- **Individual connections are revealed only as ban evidence,** for the accounts concerned.


## What is deliberately not public

The live detection thresholds and the investigation playbook; publishing them would teach farms what to avoid. The values
in `trust_sim.py` are modelling assumptions for the simulation, not the live thresholds. The live thresholds will be
committed by hash before the genesis event, so anyone can check afterwards that they were not changed.
