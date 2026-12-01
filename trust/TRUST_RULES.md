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

## Genesis: Bits for play milestones

The genesis event lasts 30 days and is open to anyone 13 or over; no purchase is required.

An account earns Bits when its verified play reaches each milestone. Later hours pay more than early ones:

| Verified play | 2 h | 5 h | 10 h | 20 h | 40 h | 80 h |
| --- | --- | --- | --- | --- | --- | --- |
| Units on reaching it | 0.5 | 1.5 | 4 | 10 | 25 | 60 |

- **Verified play** is time with real input in a game. One person counts in one place at a time, and winning runs
  are replayed on our servers.
- **The first milestone** also needs play on 3 different days, and playing with someone outside the inviter's own
  group of accounts.
- **Inviters** earn 10% of each milestone their direct invitees reach. The share steps down as one person brings in
  more players, and the inviter must be a verified player too. Invites never pay along a chain.
- **One flat value per unit.** If the total would pass 20T Bits, everything is scaled down equally at the close.
  Bits not paid out are never created.

## Trust tiers

| Tier | Reached by | Can send Bits |
| --- | --- | --- |
| New | joining | no (can spend) |
| Player | the first milestone | to mutual friends, within a weekly limit that grows with play |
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
- its anonymous id, the date and the rule broken;
- public evidence (graph excerpts, overlapping play, trace hashes);
- a hash of any private evidence;
- its appeal status.

Private signals (device and telemetry data) are never published, only their hash, so they can be checked later
without being exposed. Evidence hashes are anchored on the Gameladder chain.

## What is deliberately not public

The exact detection thresholds and the investigation playbook. Publishing them would teach farms what to avoid.
The values used in the simulations are committed by hash in `private_params.sha256`, so anyone can check later that
results were not produced with different numbers.
