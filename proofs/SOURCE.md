# Where these proofs come from

This folder is an unmodified copy of `proof/` from the Bitblock chain repository, at commit
`ff410792f06453a9abf73f3d172c51bc9d6899e2` (2026-11-30). The chain repository itself is not public yet.

To check the copy is unmodified once the chain repository is public, compare against that commit:
`git -C bitblock diff ff410792f06453a9abf73f3d172c51bc9d6899e2 --stat -- proof`

What the proofs cover, and what they do not, is listed claim by claim in the audit directory (`site/`).
In short:
- they prove the v3 economic rules of a Lean model of the chain;
- they do not prove the Rust code that runs it;
- several current design decisions (burned room re-minted, 100% to developers, the payout fee) are newer than these
  proofs and are marked as such.
