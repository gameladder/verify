# Where these proofs come from

This folder is an unmodified copy of `proof/` from the Bitblock chain repository, at commit
`a21f712403896a4fd781d54b5c5e44ad93f1b105` (2026-12-01): the no-burns economy (`dcd1a5e`), a one-line comment fix
(`5193ca5`), and the v3.1 weekly payout-rate controller with a 2 bps deadband (`computeDynamicLambdaV31`, 44 v3.1
theorems), now also wired into the running node. The chain repository itself is not public yet. `verify.sh` and this file are ours, not part of the copy.

To check the copy is unmodified once the chain repository is public, compare against that commit:
`git -C bitblock diff a21f712403896a4fd781d54b5c5e44ad93f1b105 --stat -- proof`

## Checked

`verify.sh` was run on 2026-12-01 against this folder (Lean 4.33.0, exit 0): a clean `lake build` of every module,
`--trust=0` compiles of the v3.1 and v3 economy files and of `MintBurn.lean`, and `#print axioms` for 32 key theorems
(22 from v3.1, 10 from v3). None rests on `sorryAx` or `Classical.choice`; each uses `[propext, Quot.sound]`,
`[propext]`, or no axioms at all. The script fails if either axiom ever comes back, or if fewer than 32 theorems report.

## What changed at this commit

`BitblockProof/BitsEconomyV31Refinement.lean` models today's supply rules: 25T genesis (20T community + 5T reserve),
at most 5T of play-driven expansion up to a 30T cap, then supply frozen at 30T, and no burns at all. Its accounting
identity is `balances + pools + reserve = G_0 + cumExpansionE`, with no burned or replacement-minted counter. The
earlier design (burning a quarter of every trading fee and re-minting burned room after the cap) is withdrawn; the
claims on the audit page that it had marked Conflict or Needs proof are now proven against v3.1:

- conservation: `applyBitsV31Step_preserves_valid`, `applyBitsV31Block_preserves_valid`;
- the cap: `validStateV31_outstanding_le_cap`, `applyBitsV31Block_outstanding_le_cap`;
- nothing minted after the cap: `settleWeekV31_postCap_zero_mint`, with the negative control
  `settleWeekV31_rejects_minting_past_cap`;
- the reserve: `keylessReserveV31_non_settlement_never_decreases`, `keylessReserveV31_settleWeek_draw_bounded`;
- the supporter account: `supporterWithdraw_forbids_over_withdrawal`, `applyBitsV31Block_supporter_bounded`,
  `supporterWithdraw_never_touches_reserve`, plus the timelock and multisig refusals;
- valid starting states, so none of this is vacuous: `defaultTestnet2V31GenesisState_valid`,
  `defaultNonLabPostGenesisV31State_valid`.

## Still documented gaps

The module header of `BitblockProof/BitsEconomyV31Refinement.lean` lists every model-vs-code gap. The main ones:

1. Signatures are not modelled. Admin approvals, trust-tier attestations and freezes are counts or booleans in the
   model; checking the Ed25519 signatures happens in the Rust code. That the reserve has no key is enforced in Rust.
2. Per-sender sending limits, the 72-hour forwarding hold and the 14-day payout holdback live in Rust and are not
   modelled in v3.1.
3. Who is paid in a weekly settlement, and the activity inputs, are given to the model rather than computed by it.
4. Friend proofs and guardian consent are yes/no inputs.

## What the proofs cover

- They prove the economic rules of a Lean model of the chain (v3.1 for supply, v3 for the rest).
- They do not prove the Rust code that runs it.
- Some current decisions (100% of game-pass prices to developers by contract, the 10% payout fee, payouts limited to
  verified developers, payouts from store revenue plus a buffer) are newer than these proofs and are marked as such in
  the audit page (`site/`).
