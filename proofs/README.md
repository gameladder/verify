# Bitblock proof capsule

This directory is a standalone Lean 4 model of Bitblock's smallest world core.
It does not import the Rust implementation and makes no claim about rendering,
camera arithmetic, hashing, or wall-clock scheduling.

`BitblockProof.World` gives every coordinate an unbounded integer address,
starts with only immutable origin bedrock on, stores only the finite
coordinates whose bits are on, and treats an ordered list of `on`, `off`, and
`toggle` edits as a program. Lean checks the initial world, bedrock preservation
for every edit and replay, membership laws, semantic idempotence, toggle
involution, finite support, and replay composition.

`BitblockProof.MintBurn` adds a separate duplicate-free `List` model for
literal supply accounting. Mutable supply excludes origin; mint increments it
exactly for an absent non-origin coordinate; burn decrements it exactly for a
present non-origin coordinate; protected and no-op edits preserve it; and
replay preserves origin. The separate representation is deliberate: raw list
length in `World` is not supply because that model permits duplicate storage
while treating duplicates as observationally irrelevant.

`BitblockProof.QuotedByteCost` is a separate static representation-cost proof
for the content-neutral quoted-byte codec. It proves equal cost for the two
distinct bit terms, the exact S/K/I census and atom/iota cost for every
fixed-width byte, and closed forms for every finite byte-list right spine.
Powered theorems separate left-associated PAIR, reversed-bit, and left-list
mutants even though their costs can coincide. Its SK syntax has no evaluator:
the results do not establish executable edit semantics.

`BitblockProof.ChunkRefinement` proves the arithmetic bijection between 3D
signed coordinates and `(ChunkCoord, localIndex)` under Euclidean division by
16 (`div_euclid`/`rem_euclid`), `i64` chunk-coordinate range bounds, depth-1
octant parent/child division, linear `0..4096` local voxel flattening, and a
negative control showing truncated division (`tdiv`/`tmod`) breaks `-1`.

`BitblockProof.OctreeRefinement` extends `ChunkRefinement` to a sparse chunk-map
model (`ChunkWorld` with unique chunk keys, empty-chunk eviction, and bedrock
immutability) and an 8-level octree summary pyramid (`octreeMaxDepth = 8`). It
proves lookup and full edit-replay simulation refinement against
`BitblockProof.World`, equivalence between iterative `div_euclid(2)`
(`World::flush_octree`) and direct `div_euclid(2^d)` (`World::update_octree_ancestors`)
for all signed coordinates and depths, AABB `Bounds` join-semilattice
monotonicity (`mergeBounds`), zero false-empty octant pruning, positive
occupancy and 8-bit `childMask` bounds, conservative AABB enclosure of all
descendant voxels, general downward-monotone culling soundness (frustum/ray/sweep
pruning cannot drop an occupied voxel), depth-8 root coverage, and a negative
control showing truncated division (`tdiv`) breaks octree partitioning at `-1`.
It remains an abstract Lean model over mathematical `Int` and finite lists, not
a proof over Rust's `HashMap` implementation, `i64` overflow, or `f64` camera
arithmetic.

`BitblockProof.AccountingRefinement` formalizes the `ACCOUNT-1` per-tick
action-accounting ledger corresponding to `crates/core/src/tick.rs`
(`TickActionLedger`, `TickAttempt`, `ACTION_LANE_COUNT = 10`,
`MAX_ACTIONS_PER_TICK = 65_536`). It proves the `0..9` lane-ordinal bijection,
exact partition `submitted = cameraLaneTotal + editLaneTotal + controlLaneTotal`,
fail-closed admission at `65,536` actions before mutation, base+step trace fold
preservation across all 10 lanes, per-lane reconciliation against ordered edit
attempts, and powered negative controls for swapped edit lanes (equal total,
false split), v2 control-lane dropping, and over-limit batch refusal.

`BitblockProof.CommitmentRefinement` formalizes the `COMMIT-1` fixed-width
binary Merkle Patricia Trie normalization and `CoordinateKeyV1` sign-bias
encoding corresponding to `crates/research/src/commit_state.rs` and
`crates/research/src/commit_r1.rs`. It proves exact bijection, range bounds,
strict order preservation, and scalar boundary vectors for `biasSigned64` over
all signed 64-bit integers (with a raw two's-complement negative control),
structural uniqueness of `CanonicalPat` over arbitrary fixed bit-width `rem`
(`canonicalPat_unique_of_alpha_eq` covering both 192-bit `WorldRootV1`/
`ActiveTokenRootV1` and 256-bit `EpisodeRootV1`), soundness and completeness of
canonical point proofs (`verifyPatProof_sound`, `canonicalPat_provePat_complete`),
and powered negative controls rejecting adjacent extensions, extension-to-leaf,
empty branch children, empty extension paths, forged extension-to-leaf proofs,
and non-divergent extension proofs. It remains an abstract model over Lean lists
and mathematical integers, not a verified compiler proof of Rust SHA-256 hashing
or machine code.

`BitblockProof.VmRefinement` formalizes the `VM-1` / `VM-D1` bounded deterministic
spatial interpreter corresponding to `crates/research/src/vm_1.rs` and
`crates/research/src/vm_d1.rs`. It proves the exact 8-opcode bijection
(`VmOpcode` <-> `Fin 8`), strictly positive opcode gas bounds, checked signed
64-bit `Add`/`Sub` overflow trap soundness (with a powered wrapping-addition
negative control), guaranteed finite termination (`<= prog.length` steps), gas
monotonicity, `gasUsed <= preExecutionOpGas` and `gasUsed <= gasLimit`,
stack-depth ceiling (`<= maxDepth`) and `InVmI64` preservation, fail-closed
atomic rollback soundness on trap (with a powered partial-write-leak negative
control), bedrock and program-frame write-exclusion preservation, and
disjoint-write commutation (`applyWrites_comm_of_disjoint`) directly over
`BitblockProof.World`. It remains an abstract model over Lean integers and
finite lists, not a verified compiler proof of Rust machine code or shared
consensus authority.

`BitblockProof.ConsensusSafety` formalizes the `CONSENSUS-1` weighted BFT
safety core corresponding to `crates/research/src/consensus_1.rs`
(`HotStuffTwoPhaseBftPosV1`, `QuorumCertificateV1`,
`ConsensusCommitCertificateV1`,
`AcceptedConsensusNativeParentAuthorityCertificateV1`, and
`LiveParentAuthorityRegistryV1`). It proves weighted strict `> 2/3` quorum
intersection under `3 * F < W` (`quorum_intersection_has_honest_validator`),
data-before-vote obligation (`data_before_vote_from_valid_qc`), same-view QC
uniqueness (`qc_unique_same_view_phase`, `commit_qc_unique_same_view`),
cross-view 2-phase HotStuff lock persistence by strong induction
(`no_prepare_qc_conflicting_after_commit`), full deterministic finality safety
across arbitrary views (`hotstuff_two_phase_finality_safety`), fail-closed
unique live parent-authority certificate admission rejecting replay-archive
inputs, history-start mismatches, late-valid-suffix candidates,
candidate-advanced rules, and duplicate `(parent_core_id, purpose, pos)` slots,
plus powered negative controls proving tightness of strict `> 2/3` and `< 1/3`
bounds (`relaxed_two_thirds_admits_conflicting_quorums_without_honest_overlap`
and `single_validator_over_one_third_breaks_bft_bound`). It remains an abstract
mathematical model over Lean `Nat` and finite lists, not a verified compiler
proof of Rust machine code, Ed25519 cryptography, or network liveness.

`BitblockProof.LaunchClosureRefinement` formalizes the `CHAIN-LAUNCH-1`
launch-closure bundle equations, combined DAG acyclicity, and genesis rank
bounds corresponding to `crates/research/src/chain_launch_1.rs`
(`LaunchClosureBundleV1`, `LaunchClosureExternalGenesisDependencyNodeV1`,
`LaunchClosureInternalDependencyNodeV1`, `ChainLaunchManifestV1`,
`ChainLaunchAuthorizationV1`, `ChainLaunchPackageV1`, and
`preflight_launch_closure_bundle_bytes`). It proves exact `LAYER1_DESIGN_PAPER.md`
§2 count, edge, and byte-conservation equations (`7 + |S| = |D|`,
`8 + |S| = |D| + 1`, `complete_edges = i2i + i2e + 2`,
`total_bytes = sum(E) + sum(S) + external_bytes` for both canonical `|S| = 3`
and minimal `|S| = 0`), general path acyclicity from strict rank monotonicity
(`reachable_rank_strict_lt`, `no_self_loop_of_strict_rank`,
`no_two_cycle_of_strict_rank`), the mandatory external genesis rank lower bound
(`external_genesis_rank_ge_two`, `external_genesis_rank_nonzero`,
`candidate_profile_rank_ge_three`), impossibility of reversed
`ProfileScope -> ExternalGenesis` and `DomainRegistry -> ExternalGenesis` edges,
non-self-referential release/bundle/manifest/authorization derivation, concrete
verification of the 27-edge canonical `|S| = 3` DAG, and powered negative
controls rejecting off-by-one counts, duplicate external roots, double-counted
embedded registry bytes, and rank-zero genesis. It remains an abstract
mathematical model over Lean `Nat` and finite lists, not a verified compiler
proof of Rust machine code, SHA-256 hashing, or Ed25519 cryptography.

`BitblockProof.SuccessorActivationRefinement` formalizes the
`SUCCESSOR-ACTIVATION-1` internal-only successor bundle equations, strict-rank
internal DAG acyclicity, non-serialized 3-stage acyclic authority ordering,
purpose disjointness, and dedicated migration body exclusivity corresponding to
`crates/research/src/successor_activation_1.rs` (`SuccessorActivationBundleV1`,
`SuccessorActivationInternalDependencyNodeV1`, `SuccessorActivationSignDocV1`,
`ActivationAuthorizationV1`, `DedicatedMigrationBodyV1`,
`SuccessorActivationCarrierV1`, `VerifiedSuccessorPredecessorBaseContextV1`,
`VerifiedSuccessorReleaseAuthorityContextV1`, and
`VerifiedSuccessorActivationAuthorityContextV1`). It proves exact internal-only
equations (`externalRoots = 0`, `7 + |S_s| = |D_s|`, zero duplicated prior
launch/genesis/predecessor bytes across both canonical `|S_s| = 3` / `23` edges
and minimal `|S_s| = 0` / `15` edges), general internal DAG acyclicity from
strict rank monotonicity (`succ_reachable_rank_lt`, `succ_dag_no_self_loop`,
`succ_dag_no_two_cycle`), strict ordering `evidence < admission < release`,
acyclic 3-stage causal ordering preventing activation authority from feeding
into `SuccessorActivationBundleV1`, strict `ReleaseAuthority ≠ ActivationAuthority`
purpose disjointness with replay-archive and partial-occurrence exclusion,
exclusive `DedicatedMigrationBodyV1` enforcement (`0` txs, `0` app subticks,
`1` migration transition), and powered negative controls. It remains an abstract
mathematical model over Lean `Nat` and finite lists, not a verified compiler
proof of Rust machine code, SHA-256 hashing, or Ed25519 cryptography.

`BitblockProof.BitsEconomyRefinement` formalizes the `BITS-ECONOMY-1` 6-opcode
Bits creator-economy state machine (`Transfer`, `PurchaseSplit`, `TestnetGrant`,
`SimulatedPayout`, `IdentityBind`, `L2Anchor`) corresponding to
`crates/research/src/bits_economy_1.rs` (`BitsGenesisConfigV1`,
`BitsTransferV1`, `BitsPurchaseSplitV1`, `BitsTestnetGrantV1`,
`BitsSimulatedPayoutV1`, `BitsIdentityBindV1`, `BitsL2AnchorV1`,
`BitsDelegationGrantV1`, `BitsEconomyStateV1`, `compute_purchase_split`,
`BitsEconomyStateV1::apply_signed_tx`, and
`BitsEconomyStateV1::register_purchase_delegation`). It proves exact integer
`80/20` creator/platform split conservation and floor bounds (`0%` transfer tax),
duplicate-free balance-map closed total-supply conservation across every single
opcode and arbitrary finite transaction blocks (`applyBitsBlock_preserves_totalSupply`),
fail-closed atomic rejection rollback (`applyBitsTx_atomic_rollback_on_reject`),
structural `lab = false` refusal for `TestnetGrant` and `SimulatedPayout`,
zero balance mutation and strict monotone epochs for `L2Anchor`, Cross-Session
Amendment 1 `ActorIdV1` balance invariance and automatic delegation revocation
on key rotation, non-transitive depth-1 delegation cap enforcement
(`maxBitsPerTx`, `maxBitsTotal`, `expiresAtHeight`, no depth-2 sub-delegation,
and no delegated transfer or payout), replay-set monotonicity and duplicate
order/grant/payout rejection, and powered negative controls (unbounded basis
points, positive transfer tax, out-of-pool runtime minting, and `lab = false`
signup grants). It remains an abstract mathematical model over Lean `Nat`,
`Bool`, and finite lists, not a verified compiler proof of Rust machine code,
SHA-256 hashing, or Ed25519 cryptography.

`BitblockProof.BitsEconomyV3Refinement` formalizes the `BITS-ECONOMY-3` +
`BITS-SAFETY-3` capped weekly economy and value-safety state machine
corresponding to `crates/research/src/bits_economy_3.rs` (`BitsV3Cfg`,
`BitsV3State`, `BitsV3Op`, `applyBitsV3Step`, `applyBitsV3Block`,
`computeDynamicLambdaV3`, `updateEmaInflowV3`, `updateEmaNFastV3`,
`updateEmaNSlowV3`). Checked under `lake env lean --trust=0` with zero `sorry`,
zero custom axioms, and zero `Classical.choice` across all 43 theorems (verified
mechanically via `#print axioms`):
- **No axioms (`[]`, 17 theorems):** `weeklyScheduleD_unique`,
  `weeklyScheduleD_monotone`, `clampNat_bounds`,
  `dynamicLambdaV3_kRes500_anti_wash_vector`, `defaultTestnet2GenesisState_valid`,
  `defaultNonLabGenesisState_valid`, `applyBitsV3Step_rollback_on_reject`,
  `applyBitsV3Step_freshMintedF_monotone`, `settleWeekV3_lambda_derived_from_state`,
  `skillPrizeV3_forbids_paid_entry`, `testnet_forbids_redemption`,
  `lab_forbids_redemption`, `testnet_forbids_redemption_settlement`,
  `lab_forbids_redemption_settlement`, `settleRedemption_forbids_early_settlement`,
  `unverified_stranger_transfer_blocked`, `unclamped_lambda_exceeds_reserve`.
- **`[propext]` only (6 theorems):** `dynamicLambdaV3_in_bounds`,
  `dynamicLambdaV3_slew_bounded`, `keylessReserveV3_non_settlement_never_decreases`,
  `requestRedemption_records_holdUntilHeight`,
  `redemption_holdback_enforced_from_request`, `minor_redemption_requires_guardian`.
- **`[propext, Quot.sound]` (20 theorems):** `ceilBpsV3_pos_of_pos`,
  `floorBpsV3_le_self`, `transferTaxV3_pos_and_lt_gross`,
  `purchaseSplitV3_exact_conservation`, `secondaryTradeV3_exact_conservation`,
  `cloneLinearSum_mul_le`, `cloneSplit_sum_le_pool`, `clampInt_bounds`,
  `dynamicLambdaV3_budget_le_reserve`, `balCreditList_noDup`,
  `balCreditList_totalSupply`, `applyBitsV3Step_preserves_valid`,
  `applyBitsV3Block_preserves_valid`, `keylessReserveV3_settleWeek_draw_bounded`,
  `applyBitsV3Block_freshMintedF_le_cap`, `settleWeekV3_postCap_zero_fresh`,
  `settleWeekV3_rejects_minting_past_cap`,
  `mutatedBurnSettleRedemption_violates_conservation`,
  `burning_redemption_breaks_conservation`, `minting_past_cap_breaks_cap`.

It proves non-vacuity via concrete genesis
witnesses (`defaultTestnet2GenesisState_valid` and
`defaultNonLabGenesisState_valid`), exact zero-burn conservation and hard
cumulative cap preservation (`applyBitsV3Step_preserves_valid`,
`applyBitsV3Block_preserves_valid`, `applyBitsV3Step_freshMintedF_monotone`,
`applyBitsV3Block_freshMintedF_le_cap`, `settleWeekV3_postCap_zero_fresh`),
atomic rejection rollback (`applyBitsV3Step_rollback_on_reject`), L4 key-less
reserve purity (`keylessReserveV3_non_settlement_never_decreases`,
`keylessReserveV3_settleWeek_draw_bounded`), state-derived integer EMA and
dynamic `lambda_w` bounds/slew limits (`settleWeekV3_lambda_derived_from_state`,
`dynamicLambdaV3_in_bounds`, `dynamicLambdaV3_slew_bounded`,
`dynamicLambdaV3_budget_le_reserve`, `dynamicLambdaV3_kRes500_anti_wash_vector`),
exact integer `q`-th root issuance uniqueness/monotonicity and linear
clone-proof splitting (`weeklyScheduleD_unique`, `weeklyScheduleD_monotone`,
`cloneSplit_sum_le_pool`), fail-closed value-safety and 14-day redemption
holdback laws (`skillPrizeV3_forbids_paid_entry`, `testnet_forbids_redemption`,
`lab_forbids_redemption`, `testnet_forbids_redemption_settlement`,
`lab_forbids_redemption_settlement`, `requestRedemption_records_holdUntilHeight`,
`settleRedemption_forbids_early_settlement`,
`redemption_holdback_enforced_from_request`,
`minor_redemption_requires_guardian`, `unverified_stranger_transfer_blocked`),
step-function negative controls (`settleWeekV3_rejects_minting_past_cap`,
`mutatedBurnSettleRedemption_violates_conservation`), and standalone arithmetic
boundary facts (`burning_redemption_breaks_conservation`,
`minting_past_cap_breaks_cap`, `unclamped_lambda_exceeds_reserve`). It remains
an abstract mathematical model over unbounded Lean `Nat`/`Int` and finite lists
(see its module header for the complete list of model-vs-implementation gaps:
caller-supplied attestation booleans, Rust-only gift caps and broker inbound
choke, Rust `is_system_actor` signer refusal, abstract oracle `totalActiveMilli`
/ `dW` / `payouts` inputs, fixed-width `u128`/`u64` saturating arithmetic, and
pre-v3.1 Rust `validate()`/`settle_redemption()` guard parity).

`BitblockProof.BitsEconomyV31Refinement` formalizes the revised `BITS-ECONOMY-3.1` +
`BITS-TRUST-3.1` state machine (**NO BURNS, EVER** — `PRIORITIES 3n.1 REVISED 'a'`)
corresponding to `crates/research/src/bits_economy_3_1.rs` (`BitsV31Config`, `BitsV31State`,
`BitsV31Op`, `applyBitsV31Step`, `applyBitsV31Block`, `effectiveTierV31`,
`gentleRunwayLambdaCfgV31`). Checked under `lake env lean --trust=0` with zero `sorry`,
zero custom axioms, zero warnings, and zero `Classical.choice` across all 44 theorems
(verified mechanically via `#print axioms`):
- **No axioms (`[]`, 25 theorems):** `defaultTestnet2V31Config_valid`,
  `defaultNonLabPostGenesisV31Config_valid`, `gentleRunwayLambda_w1_vector`,
  `gentleRunwayLambda_deadband_holds_1bps_chatter`, `gentleRunwayLambda_deadband_moves_2bps`,
  `settleWeekV31_rejects_minting_past_cap`, `applyBitsV31Step_rollback_on_reject`,
  `keylessReserveV31_non_settlement_never_decreases`,
  `settleWeekV31_lambda_derived_from_state`, `supporterWithdraw_never_touches_reserve`,
  `supporterWithdraw_forbids_over_withdrawal`, `supporterWithdraw_forbids_early_timelock`,
  `supporterWithdraw_forbids_insufficient_multisig`,
  `genesisPhase_forbids_redemption_request`, `genesisPhase_forbids_redemption_settlement`,
  `lab_forbids_redemption_request_v31`, `lab_forbids_redemption_settlement_v31`,
  `tier0_send_blocked`, `stale_version_attestation_rejected`,
  `freezeAccount_preserves_all_balances`,
  `frozen_forbids_transfer_and_preserves_balance`,
  `frozen_forbids_purchase_and_preserves_balance`,
  `frozen_forbids_supporterDonate_and_preserves_balance`,
  `frozen_forbids_redemption_request_and_preserves_balance`,
  `frozen_forbids_redemption_settlement_and_preserves_balance`.
- **`[propext]` only (9 theorems):** `dynamicLambdaV31_in_bounds`,
  `dynamicLambdaV31_slew_bounded`, `dynamicLambdaV31_deadband_holds`,
  `tierRecGetV31_set_self`, `genesisStateV31_valid`,
  `defaultTestnet2V31GenesisState_valid`, `defaultNonLabPostGenesisV31State_valid`,
  `settleWeekV31_postCap_zero_mint`,
  `redemptionsDisabled_forbids_redemption_settlement_v31`.
- **`[propext, Quot.sound]` (10 theorems):** `validStateV31_outstanding_le_cap`,
  `validStateV31_supporter_bounded`, `applyBitsV31Step_preserves_valid`,
  `applyBitsV31Block_preserves_valid`, `applyBitsV31Block_outstanding_le_cap`,
  `keylessReserveV31_settleWeek_draw_bounded`, `applyBitsV31Block_supporter_bounded`,
  `primaryPurchase_100pct_to_developer_default`, `expired_tier_blocks_send`,
  `higher_version_attestation_downgrades_immediately`.

It proves concrete non-vacuity (`30T` cap, `25T = 20T + 5T` genesis, `gentle_runway`
`300/150/800/200/150/50`, Week-1 `350 bps` parity vector), `L2'` exact no-burn
conservation (`balances + pools + reserve = G_0 + cumExpansionE`), `L3'` hard `30T`
permanent supply cap and unconditional post-cap `0` fresh mint (`settleWeekV31_postCap_zero_mint`,
`0%` long-term inflation), `L4` keyless reserve purity and `L_supporter`
(`withdrawn ≤ given`, reserve untouched, `2-of-3` + `72 h` timelock), `B2` `100%`
developer primary purchases, `B4` `genesis_phase` and `lab` redemption refusal on both
request and settlement (matching Rust `bits_economy_3_1.rs` parity closure), `B5`
age-neutral `T0..T3` expiry fail-closed and immediate post-flag version downgrade, and
`B6` zero-confiscation account freeze/unfreeze. It remains an abstract mathematical model
over Lean `Nat`/`Int` and finite lists (see its module header for model-vs-implementation
gaps: Ed25519 signatures, Rust-only sending ramp/holds/inbound choke, `is_system_actor`
signer refusal, and `u128`/`u64` fixed-width bounds).

`LadderLangQuotedByteParity.lean` is deliberately outside the standalone
Bitblock target. Run it from the separately pinned LadderLang checkout at commit
`59042265167b8f40700a891d890fde8015bcade9`; it asks LadderLang's own
`Lam.costChecked` to reproduce the bit, `PAIR`, byte, and two-byte-spine costs,
and verifies that an open term is refused. This is a dependency/parity assay,
not a claim that the two repositories share a verified compiler.

`ladderlang-transition-v1/` is a separate, self-contained copy of the exact
two-source transitive closure needed to run a finite one-bit transition truth
table under LadderLang's actual bounded reducer. Its verifier checks copied
source SHA-256 values before building (`verify.ps1` on Windows, or manifest
SHA-256 verification + `lake build` + `lake env lean --trust=0
BitblockLadderTransition.lean` on Linux/macOS, also enforced in CI). It retains
`HOLD`, `RAN`, and `GREW` outcomes, and is not a Rust refinement or general
semantic bridge.

These are abstract mathematical models. They do not prove that the Rust world,
renderer, hash/receipt encoding, network, or consensus implementation refines
either model.

Build from this directory with:

```powershell
lake build
```
