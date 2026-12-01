# Where these proofs come from

This folder is an unmodified copy of `proof/` from the Bitblock chain repository, at commit
`ff410792f06453a9abf73f3d172c51bc9d6899e2` (2026-11-30). The chain repository itself is not public yet.

To check the copy is unmodified once the chain repository is public, compare against that commit:
`git -C bitblock diff ff410792f06453a9abf73f3d172c51bc9d6899e2 --stat -- proof`

## Known gaps at this commit

An independent review on 2026-12-01 found these; the chain team is fixing them, and this mirror will be re-pinned to the
fixing commit:

1. The design notes claim the proofs use only `[propext, Quot.sound]`; several key theorems also use `Classical.choice`
   (a standard axiom; nothing is unsound, but the claim is wrong).
2. The keyless-reserve law (L4) has no theorem of that name; the model has no keys or signers.
3. Weekly settlement takes its recipients and inputs as free arguments; the payout amount is bounded, who is paid is not.
4. `testnet_forbids_redemption` covers requesting a redemption, not settling one; lab mode is not modelled.
5. The redemption hold has no lower bound in the config rules (0 blocks is valid), and no valid genesis state is exhibited.
6. Friend proofs and guardian consent are yes/no inputs to the step, and gift caps exist only in the Rust code.

What the proofs cover, and what they do not, is listed claim by claim in the audit directory (`site/`).
In short:
- they prove the v3 economic rules of a Lean model of the chain;
- they do not prove the Rust code that runs it;
- several current design decisions (burned room re-minted, 100% to developers, the payout fee) are newer than these
  proofs and are marked as such.
