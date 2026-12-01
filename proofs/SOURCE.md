# Where these proofs come from

This folder is an unmodified copy of `proof/` from the Bitblock chain repository, at commit
`86f15d5738aa85af3c2fbefe1fbf52ed20ef988b` (2026-12-01, "resolve BitsEconomyV3Refinement Lean 4 audit findings
(A1–A6)"). The chain repository itself is not public yet. `verify.sh` and this file are ours, not part of the copy.

To check the copy is unmodified once the chain repository is public, compare against that commit:
`git -C bitblock diff 86f15d5738aa85af3c2fbefe1fbf52ed20ef988b --stat -- proof`

## Checked

`verify.sh` was run on 2026-12-01 against this folder on a separate machine (Lean 4.33.0): a clean `lake build` of every
module, `--trust=0` compiles of the v3 economy and mint/burn files, and `#print axioms` for 17 key theorems. None rests
on `sorryAx` or `Classical.choice`; each uses `[propext, Quot.sound]`, `[propext]`, or no axioms at all. The script fails
if either axiom ever comes back.

## The review findings from 2026-12-01, at this commit

An independent review of the previous mirror (`ff41079`) found six gaps. This commit resolves them as follows:

1. **Axiom claim.** Fixed. `Classical.choice` is gone from all 43 v3 theorems; the axiom lists above are printed, not
   claimed.
2. **Keyless reserve (L4).** Fixed. Named theorems now state it: `keylessReserveV3_non_settlement_never_decreases` (no
   step other than weekly settlement can lower the reserve) and `keylessReserveV3_settleWeek_draw_bounded`. Still
   modelled, not proved of the Rust code: the Rust refusal of system-actor signers.
3. **Settlement inputs.** Partly fixed. The weekly rate is now derived from chain state
   (`settleWeekV3_lambda_derived_from_state`). Still a documented gap: who is paid, and the activity inputs, are given
   to the model rather than computed by it.
4. **Redemption settlement in test modes.** Fixed: `testnet_forbids_redemption_settlement` and
   `lab_forbids_redemption_settlement` cover settling, not only requesting.
5. **Holdback and genesis.** Fixed. The 14-day hold is enforced from the request (`redemption_holdback_enforced_from_request`,
   `settleRedemption_forbids_early_settlement`), and valid genesis states are exhibited
   (`defaultTestnet2GenesisState_valid`, `defaultNonLabGenesisState_valid`), so the rules are not vacuous.
6. **Attestations and gift caps.** Still a documented gap: friend proofs and guardian consent are yes/no inputs to the
   model, and gift caps exist only in the Rust code.

The module header of `BitblockProof/BitsEconomyV3Refinement.lean` lists every model-vs-code gap.

## What the proofs cover

- They prove the v3 economic rules of a Lean model of the chain.
- They do not prove the Rust code that runs it.
- Some current design decisions (burned room re-minted, 100% to developers, the payout fee, payouts from store revenue
  plus a buffer) are newer than these proofs and are marked as such in the audit directory (`site/`).
