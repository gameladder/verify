#!/usr/bin/env bash
# Compiles the Bits economy proofs with no trusted shortcuts and prints the axioms each key theorem rests on.
# Needs elan (https://github.com/leanprover/elan); the toolchain in lean-toolchain is installed automatically.
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")"

echo "== building every proof module from source (nothing reused from a previous build)"
rm -rf .lake/build
lake build BitblockProof

for f in BitblockProof/BitsEconomyV3Refinement.lean BitblockProof/MintBurn.lean; do
  echo "== compiling $f (--trust=0)"
  lake env lean --trust=0 "$f"
done

tmp=$(mktemp -d)
cp BitblockProof/BitsEconomyV3Refinement.lean "$tmp/Axioms.lean"
for t in applyBitsV3Block_preserves_valid applyBitsV3Block_freshMintedF_le_cap settleWeekV3_postCap_zero_fresh \
         dynamicLambdaV3_in_bounds dynamicLambdaV3_slew_bounded unverified_stranger_transfer_blocked \
         minor_redemption_requires_guardian skillPrizeV3_forbids_paid_entry testnet_forbids_redemption \
         transferTaxV3_pos_and_lt_gross purchaseSplitV3_exact_conservation; do
  echo "#print axioms BitblockProof.$t" >> "$tmp/Axioms.lean"
done
echo "== axioms"
lake env lean "$tmp/Axioms.lean"
rm -rf "$tmp"
echo "== done: every theorem above compiled; no 'sorryAx' should appear in the axiom lists"
