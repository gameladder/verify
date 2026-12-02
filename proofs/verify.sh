#!/usr/bin/env bash
# Compiles the Bits economy proofs with no trusted shortcuts and prints the axioms each key theorem rests on.
# Needs elan (https://github.com/leanprover/elan); the toolchain in lean-toolchain is installed automatically.
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")"

echo "== building every proof module from source (nothing reused from a previous build)"
rm -rf .lake/build
lake build BitblockProof

for f in BitblockProof/BitsEconomyV31Refinement.lean BitblockProof/BitsEconomyV3Refinement.lean BitblockProof/MintBurn.lean; do
  echo "== compiling $f (--trust=0)"
  lake env lean --trust=0 "$f"
done

tmp=$(mktemp -d)
printf 'import BitblockProof.BitsEconomyV31Refinement\n' > "$tmp/Axioms.lean"
# v3.1, today's rules (no burns): conservation, the 30T cap, nothing minted after it, the keyless reserve,
# the supporter account, and the freeze that never confiscates.
for t in applyBitsV31Step_preserves_valid applyBitsV31Block_preserves_valid validStateV31_outstanding_le_cap \
         applyBitsV31Block_outstanding_le_cap settleWeekV31_postCap_zero_mint settleWeekV31_rejects_minting_past_cap \
         keylessReserveV31_non_settlement_never_decreases keylessReserveV31_settleWeek_draw_bounded \
         settleWeekV31_lambda_derived_from_state applyBitsV31Step_rollback_on_reject \
         supporterWithdraw_never_touches_reserve supporterWithdraw_forbids_over_withdrawal \
         applyBitsV31Block_supporter_bounded primaryPurchase_100pct_to_developer_default \
         genesisPhase_forbids_redemption_settlement defaultTestnet2V31GenesisState_valid \
         defaultNonLabPostGenesisV31State_valid freezeAccount_preserves_all_balances \
         frozen_forbids_transfer_and_preserves_balance dynamicLambdaV31_in_bounds \
         dynamicLambdaV31_slew_bounded dynamicLambdaV31_deadband_holds; do
  echo "#print axioms BitblockProof.$t" >> "$tmp/Axioms.lean"
done
# v3, still cited for the parts v3.1 builds on (the weekly rate, transfer rules, test-mode redemption guards).
for t in dynamicLambdaV3_in_bounds dynamicLambdaV3_slew_bounded unverified_stranger_transfer_blocked \
         minor_redemption_requires_guardian skillPrizeV3_forbids_paid_entry testnet_forbids_redemption \
         transferTaxV3_pos_and_lt_gross purchaseSplitV3_exact_conservation \
         testnet_forbids_redemption_settlement redemption_holdback_enforced_from_request; do
  echo "#print axioms BitblockProof.$t" >> "$tmp/Axioms.lean"
done
echo "== axioms"
lake env lean "$tmp/Axioms.lean" | tee "$tmp/axioms.txt"
n=$(grep -c "depends on axioms\|does not depend on any axioms" "$tmp/axioms.txt" || true)
if [ "$n" -ne 32 ]; then
  echo "FAIL: expected 32 axiom reports, got $n"; rm -rf "$tmp"; exit 1
fi
if grep -q "sorryAx\|Classical.choice" "$tmp/axioms.txt"; then
  echo "FAIL: a key theorem rests on sorryAx or Classical.choice"; rm -rf "$tmp"; exit 1
fi
rm -rf "$tmp"
echo "== done: every theorem above compiled; none rests on sorryAx or Classical.choice"
