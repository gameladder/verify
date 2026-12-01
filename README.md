# Gameladder verify

The public, checkable parts of Gameladder's economy and trust system, published at
[verify.gameladder.io](https://verify.gameladder.io).

| Folder | What it holds | How to check it |
| --- | --- | --- |
| `site/` | The audit directory: every claim about Bits, traced to its evidence | open `site/index.html`; its checks run in the browser |
| `proofs/` | Lean 4 proofs of the chain's economic rules, mirrored from the chain repository at a pinned commit | `proofs/verify.sh` (needs Lean 4.33 via elan) |
| `economy/` | The supply simulation: 20 years, rules fixed before the runs, bad designs that must fail | `python economy/cap_sim2.py` |
| `trust/` | The trust rules, the fake-account simulation, the attack strategies (written blind by a separate red team) and the results | `python trust/trust_sim.py` |

The live page is served by `worker.js` straight from `site/index.html` in this repository, so it always matches what is committed here.

Everything here is a model or a proof of a model, not the running chain. Each claim in the audit directory says
which.

Bits have no monetary value while the chain is a testnet. Nothing here is an offer or a promise of value.
