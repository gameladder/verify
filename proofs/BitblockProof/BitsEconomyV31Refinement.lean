import BitblockProof.BitsEconomyV3Refinement

namespace BitblockProof

/-!
`BITS-ECONOMY-3.1` + `BITS-TRUST-3.1`: Formal verification of the revised `30T` hard-cap Bits
economy (**NO BURNS, EVER** — `25T = 20T community + 5T reserve` genesis baseline, `5T` play-driven
expansion headroom, then supply permanently frozen at `30T` with `0%` long-term inflation and all
rewards routed strictly through the key-less reserve), `100%` developer primary purchases + `10%`
developer-payout platform fee, separate public supporter account (`0x39`/`0x3A`, `2-of-3` multisig
+ `72 h` timelock, `withdrawn ≤ given`, reserve untouched), `genesis_phase` gate, age-neutral trust
tiers (`T0..T3` via `0x33` with mandatory expiry and strictly monotonic version for immediate
post-flag downgrade), and zero-confiscation account freeze/unfreeze (`0x3B`), corresponding to
`crates/research/src/bits_economy_3_1.rs`.

## Verified Scope (checked under `lake env lean --trust=0`, zero `sorry`, zero `Classical.choice`)

Every theorem in this module depends on at most `[propext, Quot.sound]` (zero `Classical.choice`,
verified mechanically via `#print axioms` across all declarations):
- **Concrete non-vacuity genesis witnesses:** `defaultTestnet2V31GenesisState_valid` (`30T` cap,
  `25T = 20T + 5T` genesis, `gentle_runway` `300/150/800/200/150/50`, `100%` developer primary
  sales, `2-of-3` + `86,400` block timelock, `lab = true`, `genesis_phase = true`,
  `redemptions_enabled = false`) and `defaultNonLabPostGenesisV31State_valid`, plus exact
  `gentleRunwayLambda_w1_vector` (`350 bps`) parity with Rust and Python.
- **`L2'` exact no-burn conservation (`balances + pools + reserve = G_0 + cumExpansionE`):**
  `applyBitsV31Step_preserves_valid` and `applyBitsV31Block_preserves_valid`.
- **`L3'` hard `30T` permanent supply cap & post-cap `0` fresh mint:** `validStateV31_outstanding_le_cap`,
  `applyBitsV31Block_outstanding_le_cap`, `settleWeekV31_postCap_zero_mint`, and negative control
  `settleWeekV31_rejects_minting_past_cap`.
- **`L4` keyless reserve purity & `L_supporter`:** `keylessReserveV31_non_settlement_never_decreases`,
  `keylessReserveV31_settleWeek_draw_bounded`, `supporterWithdraw_never_touches_reserve`,
  `supporterWithdraw_forbids_over_withdrawal`, `supporterWithdraw_forbids_early_timelock`,
  `supporterWithdraw_forbids_insufficient_multisig`, and `applyBitsV31Block_supporter_bounded`.
- **`B4` `genesis_phase` & `lab` redemption guards (closing Part A A4/A6):**
  `genesisPhase_forbids_redemption_request`, `genesisPhase_forbids_redemption_settlement`,
  `lab_forbids_redemption_request_v31`, `lab_forbids_redemption_settlement_v31`,
  `redemptionsDisabled_forbids_redemption_settlement_v31`, and
  `primaryPurchase_100pct_to_developer_default`.
- **`B5` age-neutral trust tiers (`expiry` + monotonic `version`) & `B6` zero-confiscation freeze:**
  `tier0_send_blocked`, `expired_tier_blocks_send`,
  `higher_version_attestation_downgrades_immediately`, `stale_version_attestation_rejected`,
  `freezeAccount_preserves_all_balances`, `frozen_forbids_transfer_and_preserves_balance`,
  `frozen_forbids_purchase_and_preserves_balance`,
  `frozen_forbids_supporterDonate_and_preserves_balance`,
  `frozen_forbids_redemption_request_and_preserves_balance`, and
  `frozen_forbids_redemption_settlement_and_preserves_balance`.
- **Atomic rejection rollback & state-derived `lambda_w`:** `applyBitsV31Step_rollback_on_reject`
  and `settleWeekV31_lambda_derived_from_state`.

## Abstract Model Scope & Documented Model-vs-Implementation Gaps

This file is an abstract mathematical model over Lean `Nat`, `Int`, `Bool`, and finite association
lists (not a verified compiler refinement of Rust machine code). Known model-vs-implementation
gaps relative to `crates/research/src/bits_economy_3_1.rs`:
1. **Cryptographic signatures:** Ed25519 signature verification (`TrustTierAttestationV31`,
   `AccountFreezeV1`, `SignedMutualFriendProofV1`) and Gameladder-custodied `supporter_admin_keys`
   pubkey set membership live in Rust; Lean models authorization booleans / approval counts.
2. **Per-sender velocity windows & holds:** The verified-play-hours weekly sending ramp,
   `72 h` forwarding hold, `14 d` transferred-Bits payout holdback, and `5`-sender `T1` inbound
   choke live in Rust `weekly_counters` / hold queues and are not modeled in Lean.
3. **Key-less reserve signer refusal:** Lean separates `reserveBits : Nat` structurally from user
   `balances`, whereas Rust additionally enforces `is_system_actor` signer refusal on all 6 system
   actors.
4. **Weekly oracle inputs & fixed-width integers:** Lean uses unbounded `Nat`/`Int` and takes
   abstract `(totalActiveMilli, dW, payouts)` on `.settleWeek` (while deriving EMAs and `lambda_w`
   internally from state); Rust computes `d_w` via `U1280` binary search and checks fixed-width
   `u128`/`u64` overflow via `checked_add`/`saturating_*`.
-/

/-! ## Section 1: Age-Neutral Trust Tiers (`T0..T3`), Freeze & Supporter Records -/

/-- B5 age-neutral on-chain trust tier (`T0..T3`; zero age or minor flags on chain). -/
inductive TrustTierV31 where
  | t0New
  | t1Player
  | t2Trusted
  | t3PayoutApproved
deriving DecidableEq, Repr

/-- Per-actor trust-tier record with mandatory expiry and strictly monotonic version (`0x33`). -/
structure TierRecordV31 where
  tier : TrustTierV31
  attestationVersion : Nat
  expiresAtHeight : Nat
  playHoursMilli : Nat
deriving DecidableEq, Repr

def defaultTierRecordV31 : TierRecordV31 := {
  tier := .t0New
  attestationVersion := 0
  expiresAtHeight := 0
  playHoursMilli := 0
}

abbrev TierMapV31 := List (Nat × TierRecordV31)

def tierRecGetV31 : TierMapV31 → Nat → TierRecordV31
  | [], _ => defaultTierRecordV31
  | (k, v) :: rest, actor => if k = actor then v else tierRecGetV31 rest actor

def tierRecSetV31 : TierMapV31 → Nat → TierRecordV31 → TierMapV31
  | [], actor, rec => [(actor, rec)]
  | (k, v) :: rest, actor, rec =>
      if k = actor then (k, rec) :: rest else (k, v) :: tierRecSetV31 rest actor rec

theorem tierRecGetV31_set_self (m : TierMapV31) (actor : Nat) (rec : TierRecordV31) :
    tierRecGetV31 (tierRecSetV31 m actor rec) actor = rec := by
  induction m with
  | nil => simp [tierRecSetV31, tierRecGetV31]
  | cons hd tl ih =>
      rcases hd with ⟨k, v⟩
      unfold tierRecSetV31
      cases h : decide (k = actor) with
      | true =>
          have hk : k = actor := of_decide_eq_true h
          rw [if_pos hk]
          unfold tierRecGetV31
          rw [if_pos hk]
      | false =>
          have hk : k ≠ actor := of_decide_eq_false h
          rw [if_neg hk]
          unfold tierRecGetV31
          rw [if_neg hk]
          exact ih

/-- Fail-closed effective tier at block height `h`: unattested or expired records fall back to `T0`. -/
def effectiveTierV31 (m : TierMapV31) (actor h : Nat) : TrustTierV31 :=
  let tr := tierRecGetV31 m actor
  if tr.expiresAtHeight > 0 ∧ h ≤ tr.expiresAtHeight then tr.tier else .t0New

/-- Per-actor zero-confiscation freeze record (`0x3B`). -/
structure FreezeRecordV31 where
  frozen : Bool
  freezeVersion : Nat
deriving DecidableEq, Repr

def defaultFreezeRecordV31 : FreezeRecordV31 := {
  frozen := false
  freezeVersion := 0
}

abbrev FreezeMapV31 := List (Nat × FreezeRecordV31)

def freezeGetV31 : FreezeMapV31 → Nat → FreezeRecordV31
  | [], _ => defaultFreezeRecordV31
  | (k, v) :: rest, actor => if k = actor then v else freezeGetV31 rest actor

def freezeSetV31 : FreezeMapV31 → Nat → FreezeRecordV31 → FreezeMapV31
  | [], actor, rec => [(actor, rec)]
  | (k, v) :: rest, actor, rec =>
      if k = actor then (k, rec) :: rest else (k, v) :: freezeSetV31 rest actor rec

def isFrozenV31 (m : FreezeMapV31) (actor : Nat) : Bool :=
  (freezeGetV31 m actor).frozen

/-- Pending developer payout escrow entry (`0x35`–`0x36`). -/
structure RedemptionEntryV31 where
  reqId : Nat
  requester : Nat
  amountBits : Nat
  holdUntilHeight : Nat
deriving DecidableEq, Repr

def findRedemptionV31 : List RedemptionEntryV31 → Nat → Option RedemptionEntryV31
  | [], _ => none
  | e :: rest, rid => if e.reqId = rid then some e else findRedemptionV31 rest rid

def removeRedemptionV31 : List RedemptionEntryV31 → Nat → List RedemptionEntryV31
  | [], _ => []
  | e :: rest, rid => if e.reqId = rid then rest else e :: removeRedemptionV31 rest rid

/-! ## Section 2: `BITS-ECONOMY-3.1` Genesis Configuration & Concrete `testnet-2` Witnesses -/

/-- Approved `gentle_runway` dynamic `lambda_w` parameters (`300/150/800/200/150/50`) under `30T` cap. -/
def gentleRunwayLambdaCfgV31 : DynamicLambdaCfg := {
  dynamicLambda := true
  capBits := 30000000000000
  lambdaBaseBps := 300
  lambdaMinBps := 150
  lambdaMaxBps := 800
  lambdaCapDeltaBps := 200
  lambdaTargetWeeks := 14
  lambdaKResBps := 500
  lambdaResDownBps := 250
  lambdaResUpBps := 150
  lambdaKTrendBps := 200
  lambdaTrendCapBps := 150
  lambdaStepBps := 50
}

/-- Immutable `BITS-ECONOMY-3.1` genesis config mirroring `BitsV31GenesisConfig`. -/
structure BitsV31Config where
  lab : Bool
  initialGenesisPhase : Bool
  redemptionsEnabled : Bool
  capOutstandingBits : Nat
  genesisCommunityPoolBits : Nat
  genesisInitialReserveBits : Nat
  lambdaCfg : DynamicLambdaCfg
  transferTaxBps : Nat
  minTransferGross : Nat
  purchaseCreatorBps : Nat
  purchaseReserveBps : Nat
  tradeMaxRoyaltyBps : Nat
  tradeReserveBps : Nat
  devPayoutPlatformFeeBps : Nat
  supporterMultisigThreshold : Nat
  supporterWithdrawTimelockBlocks : Nat
  redemptionHoldBlocks : Nat
  maxAttestationTtlBlocks : Nat
  monthlyPayoutBufferBits : Nat
  perDevMonthlyPayoutLimitBits : Nat
deriving DecidableEq, Repr

/-- Genesis initial outstanding supply `G_0 = community_pool + initial_reserve`. -/
def genesisSupplyG0V31 (cfg : BitsV31Config) : Nat :=
  cfg.genesisCommunityPoolBits + cfg.genesisInitialReserveBits

/-- Initial expansion headroom `E_max = CAP - G_0` (`5T` under approved `testnet-2` defaults). -/
def expansionHeadroomV31 (cfg : BitsV31Config) : Nat :=
  cfg.capOutstandingBits - genesisSupplyG0V31 cfg

/-- Fail-closed genesis validation predicate matching `BitsV31GenesisConfig::validate` (including Part A guards). -/
structure ValidBitsV31Config (cfg : BitsV31Config) : Prop where
  capPos : 0 < cfg.capOutstandingBits
  g0LeCap : genesisSupplyG0V31 cfg ≤ cfg.capOutstandingBits
  lambdaCapEq : cfg.lambdaCfg.capBits = cfg.capOutstandingBits
  lambdaValid : ValidLambdaCfg cfg.lambdaCfg
  taxPos : 1 ≤ cfg.transferTaxBps
  taxLeHalf : cfg.transferTaxBps ≤ 5000
  minTransferGe2 : 2 ≤ cfg.minTransferGross
  purchaseSplitSum : cfg.purchaseCreatorBps + cfg.purchaseReserveBps = bitsV3Bps
  tradeFeesLtBps : cfg.tradeMaxRoyaltyBps + cfg.tradeReserveBps < bitsV3Bps
  devPayoutFeeLeBps : cfg.devPayoutPlatformFeeBps ≤ bitsV3Bps
  supporterThreshPos : 1 ≤ cfg.supporterMultisigThreshold
  supporterTimelockPos : 1 ≤ cfg.supporterWithdrawTimelockBlocks
  redemptionHoldPos : 1 ≤ cfg.redemptionHoldBlocks
  maxTtlPos : 1 ≤ cfg.maxAttestationTtlBlocks
  labForbidsRedemptions : cfg.lab = true → cfg.redemptionsEnabled = false
  genesisForbidsRedemptions : cfg.initialGenesisPhase = true → cfg.redemptionsEnabled = false

/-- Approved `bitblock-bits-testnet-2` v3.1 default config (`30T` cap, `25T = 20T + 5T`, `gentle_runway`,
    `100%` developer primary sales, `2-of-3` + `72 h` supporter timelock, `lab = true`, `genesis_phase = true`). -/
def defaultTestnet2V31Config : BitsV31Config := {
  lab := true
  initialGenesisPhase := true
  redemptionsEnabled := false
  capOutstandingBits := 30000000000000
  genesisCommunityPoolBits := 20000000000000
  genesisInitialReserveBits := 5000000000000
  lambdaCfg := gentleRunwayLambdaCfgV31
  transferTaxBps := 200
  minTransferGross := 2
  purchaseCreatorBps := 10000
  purchaseReserveBps := 0
  tradeMaxRoyaltyBps := 1000
  tradeReserveBps := 500
  devPayoutPlatformFeeBps := 1000
  supporterMultisigThreshold := 2
  supporterWithdrawTimelockBlocks := 86400
  redemptionHoldBlocks := fourteenDayHoldBlocksV3
  maxAttestationTtlBlocks := 806400
  monthlyPayoutBufferBits := 0
  perDevMonthlyPayoutLimitBits := 0
}

/-- Post-genesis, non-lab config witness with developer payouts enabled (`14 d` holdback). -/
def defaultNonLabPostGenesisV31Config : BitsV31Config := {
  defaultTestnet2V31Config with
  lab := false
  initialGenesisPhase := false
  redemptionsEnabled := true
}

theorem defaultTestnet2V31Config_valid : ValidBitsV31Config defaultTestnet2V31Config := by
  refine ⟨by decide, by decide, rfl,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩,
    by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro _; rfl
  · intro _; rfl

theorem defaultNonLabPostGenesisV31Config_valid :
    ValidBitsV31Config defaultNonLabPostGenesisV31Config := by
  refine ⟨by decide, by decide, rfl,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩,
    by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro h; cases h
  · intro h; cases h

/-- Deterministic v3.1 hysteresis deadband (`2 bps`): holds `prevLambdaBps` when
    `|target - prevLambdaBps| < 2` to suppress ±1 bps integer quantization chatter
    at exact post-cap steady state (fixes pre-registered P4 on S17). -/
def lambdaDeadbandBpsV31 : Nat := 2

/-- Unsigned integer absolute difference `|a - b|`. -/
def natAbsDiff (a b : Nat) : Nat :=
  if a ≤ b then b - a else a - b

/-- Exact integer dynamic `lambda_w` controller for v3.1 with deterministic hysteresis deadband,
    mirroring `compute_dynamic_lambda_v31_with_deadband` in `bits_economy_3_1.rs`. -/
def computeDynamicLambdaV31 (reserve emaInflow curS emaNFast emaNSlow prevLambdaBps : Nat)
    (g : DynamicLambdaCfg) (deadbandBps : Nat := lambdaDeadbandBpsV31) : Nat :=
  if !g.dynamicLambda then
    g.lambdaBaseBps
  else
    let target := dynamicLambdaTargetV3 reserve emaInflow curS emaNFast emaNSlow g
    if natAbsDiff target prevLambdaBps < deadbandBps then
      clampNat prevLambdaBps g.lambdaMinBps g.lambdaMaxBps
    else
      let loStep : Nat := max (prevLambdaBps - g.lambdaStepBps) g.lambdaMinBps
      let hiStep : Nat := min (prevLambdaBps + g.lambdaStepBps) g.lambdaMaxBps
      clampNat target loStep hiStep

/-- Every v3.1 weekly dynamic `lambda_w` (with deadband) lies strictly within
    `[lambdaMinBps, lambdaMaxBps]`. -/
theorem dynamicLambdaV31_in_bounds (reserve emaInflow curS emaNFast emaNSlow prevLambdaBps : Nat)
    (g : DynamicLambdaCfg) (deadbandBps : Nat) (hg : ValidLambdaCfg g)
    (hprev : g.lambdaMinBps ≤ prevLambdaBps ∧ prevLambdaBps ≤ g.lambdaMaxBps) :
    g.lambdaMinBps ≤ computeDynamicLambdaV31 reserve emaInflow curS emaNFast emaNSlow prevLambdaBps g deadbandBps ∧
    computeDynamicLambdaV31 reserve emaInflow curS emaNFast emaNSlow prevLambdaBps g deadbandBps ≤ g.lambdaMaxBps := by
  have h1 := hg.minLeBase
  have h2 := hg.baseLeMax
  unfold computeDynamicLambdaV31
  cases hd : g.dynamicLambda
  · simp only [Bool.not_false, ↓reduceIte]
    exact ⟨h1, h2⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split
    · exact clampNat_bounds prevLambdaBps g.lambdaMinBps g.lambdaMaxBps (Nat.le_trans h1 h2)
    · have hloHi : max (prevLambdaBps - g.lambdaStepBps) g.lambdaMinBps ≤
          min (prevLambdaBps + g.lambdaStepBps) g.lambdaMaxBps :=
        Nat.max_le.2 ⟨
          Nat.le_min.2 ⟨Nat.le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _),
            Nat.le_trans (Nat.sub_le _ _) hprev.2⟩,
          Nat.le_min.2 ⟨Nat.le_trans hprev.1 (Nat.le_add_right _ _),
            Nat.le_trans h1 h2⟩⟩
      have hcb := clampNat_bounds (dynamicLambdaTargetV3 reserve emaInflow curS emaNFast emaNSlow g)
        (max (prevLambdaBps - g.lambdaStepBps) g.lambdaMinBps)
        (min (prevLambdaBps + g.lambdaStepBps) g.lambdaMaxBps) hloHi
      exact ⟨Nat.le_trans (Nat.le_max_right _ _) hcb.1, Nat.le_trans hcb.2 (Nat.min_le_right _ _)⟩

/-- Every v3.1 dynamic weekly `lambda_w` update (with deadband) satisfies the per-week slew-rate
    Lipschitz bound `|lambda_w - lambda_{w-1}| ≤ lambdaStepBps` (`±50 bps/wk` under `gentle_runway`). -/
theorem dynamicLambdaV31_slew_bounded (reserve emaInflow curS emaNFast emaNSlow prevLambdaBps : Nat)
    (g : DynamicLambdaCfg) (deadbandBps : Nat) (hg : ValidLambdaCfg g) (hdyn : g.dynamicLambda = true)
    (hprev : g.lambdaMinBps ≤ prevLambdaBps ∧ prevLambdaBps ≤ g.lambdaMaxBps) :
    let lam := computeDynamicLambdaV31 reserve emaInflow curS emaNFast emaNSlow prevLambdaBps g deadbandBps
    lam ≤ prevLambdaBps + g.lambdaStepBps ∧ prevLambdaBps ≤ lam + g.lambdaStepBps := by
  have h1 := hg.minLeBase
  have h2 := hg.baseLeMax
  dsimp only
  unfold computeDynamicLambdaV31
  simp only [hdyn, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split
  · have hclamp : clampNat prevLambdaBps g.lambdaMinBps g.lambdaMaxBps = prevLambdaBps := by
      unfold clampNat
      rw [if_neg (Nat.not_lt.2 hprev.1), if_neg (Nat.not_lt.2 hprev.2)]
    rw [hclamp]
    exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
  · have hloHi : max (prevLambdaBps - g.lambdaStepBps) g.lambdaMinBps ≤
        min (prevLambdaBps + g.lambdaStepBps) g.lambdaMaxBps :=
      Nat.max_le.2 ⟨
        Nat.le_min.2 ⟨Nat.le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _),
          Nat.le_trans (Nat.sub_le _ _) hprev.2⟩,
        Nat.le_min.2 ⟨Nat.le_trans hprev.1 (Nat.le_add_right _ _),
          Nat.le_trans h1 h2⟩⟩
    have hcb := clampNat_bounds (dynamicLambdaTargetV3 reserve emaInflow curS emaNFast emaNSlow g)
      (max (prevLambdaBps - g.lambdaStepBps) g.lambdaMinBps)
      (min (prevLambdaBps + g.lambdaStepBps) g.lambdaMaxBps) hloHi
    have hsub : prevLambdaBps - g.lambdaStepBps ≤
        clampNat (dynamicLambdaTargetV3 reserve emaInflow curS emaNFast emaNSlow g)
          (max (prevLambdaBps - g.lambdaStepBps) g.lambdaMinBps)
          (min (prevLambdaBps + g.lambdaStepBps) g.lambdaMaxBps) :=
      Nat.le_trans (Nat.le_max_left _ _) hcb.1
    exact ⟨Nat.le_trans hcb.2 (Nat.min_le_left _ _), Nat.sub_le_iff_le_add.1 hsub⟩

/-- **Hysteresis Deadband Theorem:** whenever `|target - prevLambdaBps| < deadbandBps` and
    `prevLambdaBps` is already in `[lambdaMinBps, lambdaMaxBps]`, `computeDynamicLambdaV31`
    holds `prevLambdaBps` unchanged (zero chatter). -/
theorem dynamicLambdaV31_deadband_holds (reserve emaInflow curS emaNFast emaNSlow prevLambdaBps : Nat)
    (g : DynamicLambdaCfg) (deadbandBps : Nat) (hdyn : g.dynamicLambda = true)
    (hprev : g.lambdaMinBps ≤ prevLambdaBps ∧ prevLambdaBps ≤ g.lambdaMaxBps)
    (hdb : natAbsDiff (dynamicLambdaTargetV3 reserve emaInflow curS emaNFast emaNSlow g) prevLambdaBps < deadbandBps) :
    computeDynamicLambdaV31 reserve emaInflow curS emaNFast emaNSlow prevLambdaBps g deadbandBps = prevLambdaBps := by
  unfold computeDynamicLambdaV31
  simp only [hdyn, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hdb]
  unfold clampNat
  rw [if_neg (Nat.not_lt.2 hprev.1), if_neg (Nat.not_lt.2 hprev.2)]

/-- Exact parity witness: Week-1 `gentle_runway` `lambda_w` matches Rust & Python (`350 bps`). -/
theorem gentleRunwayLambda_w1_vector :
    computeDynamicLambdaV31 5000000000000 0 (min 25000000000000 30000000000000)
      1000000 1000000 300 gentleRunwayLambdaCfgV31 = 350 := by
  decide

/-- Exact parity witness (S17 `597 ↔ 598` chatter): 1 bps delta holds `597` under 2 bps deadband. -/
theorem gentleRunwayLambda_deadband_holds_1bps_chatter :
    computeDynamicLambdaV31 1674400000 100000000 30000000000000
      1000000 1000000 597 gentleRunwayLambdaCfgV31 = 597 := by
  decide

/-- Exact parity witness: 2 bps delta (`596 → 598`) steps cleanly under 2 bps deadband. -/
theorem gentleRunwayLambda_deadband_moves_2bps :
    computeDynamicLambdaV31 1674400000 100000000 30000000000000
      1000000 1000000 596 gentleRunwayLambdaCfgV31 = 598 := by
  decide

/-! ## Section 3: `BITS-ECONOMY-3.1` State Machine, Conservation (`L2'`) & Cap (`L3'`) -/

/-- Complete `BITS-ECONOMY-3.1` + `BITS-TRUST-3.1` ledger state. -/
structure BitsV31State where
  cfg : BitsV31Config
  genesisPhase : Bool
  weekIndex : Nat
  cumScheduledC : Nat
  cumExpansionE : Nat
  balances : BitsBalMap
  genesisEventPoolBits : Nat
  supporterBits : Nat
  platformFeeBits : Nat
  payoutEscrowBits : Nat
  prizeEscrowBits : Nat
  reserveBits : Nat
  supporterTotalGiven : Nat
  supporterTotalWithdrawn : Nat
  tiers : TierMapV31
  freezes : FreezeMapV31
  redemptions : List RedemptionEntryV31
  currentWeekTaxInflow : Nat
  emaInflow : Nat
  emaNFast : Nat
  emaNSlow : Nat
  lastLambdaBps : Nat
deriving DecidableEq, Repr

/-- Exact total supply `S = G_0 + cumExpansionE` (NO BURNS, EVER; frozen once `cumExpansionE = 5T`). -/
def outstandingSupplyV31 (st : BitsV31State) : Nat :=
  genesisSupplyG0V31 st.cfg + st.cumExpansionE

/-- Complete state invariant combining `L2'` no-burn conservation, `L3'` `30T` cap, `L_supporter`, and `lambda` bounds. -/
structure ValidBitsV31State (st : BitsV31State) : Prop where
  cfgValid : ValidBitsV31Config st.cfg
  balNoDup : BalNoDup st.balances
  conserved :
    balTotalSupply st.balances + st.genesisEventPoolBits + st.supporterBits +
      st.platformFeeBits + st.payoutEscrowBits + st.prizeEscrowBits + st.reserveBits =
      outstandingSupplyV31 st
  expLeSched : st.cumExpansionE ≤ st.cumScheduledC
  schedLeHeadroom : st.cumScheduledC ≤ expansionHeadroomV31 st.cfg
  supporterExact : st.supporterBits + st.supporterTotalWithdrawn = st.supporterTotalGiven
  lambdaInBounds :
    st.cfg.lambdaCfg.lambdaMinBps ≤ st.lastLambdaBps ∧
      st.lastLambdaBps ≤ st.cfg.lambdaCfg.lambdaMaxBps

/-- Any valid v3.1 state obeys the hard `30T` permanent supply cap (`S ≤ capOutstandingBits`). -/
theorem validStateV31_outstanding_le_cap (st : BitsV31State) (hv : ValidBitsV31State st) :
    outstandingSupplyV31 st ≤ st.cfg.capOutstandingBits := by
  unfold outstandingSupplyV31
  have h1 := hv.cfgValid.g0LeCap
  have h2 := hv.expLeSched
  have h3 := hv.schedLeHeadroom
  unfold expansionHeadroomV31 at h3
  omega

/-- Any valid v3.1 state obeys `supporterTotalWithdrawn ≤ supporterTotalGiven`. -/
theorem validStateV31_supporter_bounded (st : BitsV31State) (hv : ValidBitsV31State st) :
    st.supporterTotalWithdrawn ≤ st.supporterTotalGiven := by
  have h := hv.supporterExact
  omega

/-- Canonical initial genesis ledger for any `BitsV31Config`. -/
def genesisStateV31 (cfg : BitsV31Config) : BitsV31State := {
  cfg := cfg
  genesisPhase := cfg.initialGenesisPhase
  weekIndex := 0
  cumScheduledC := 0
  cumExpansionE := 0
  balances := []
  genesisEventPoolBits := cfg.genesisCommunityPoolBits
  supporterBits := 0
  platformFeeBits := 0
  payoutEscrowBits := 0
  prizeEscrowBits := 0
  reserveBits := cfg.genesisInitialReserveBits
  supporterTotalGiven := 0
  supporterTotalWithdrawn := 0
  tiers := []
  freezes := []
  redemptions := []
  currentWeekTaxInflow := 0
  emaInflow := 0
  emaNFast := 0
  emaNSlow := 0
  lastLambdaBps := cfg.lambdaCfg.lambdaBaseBps
}

theorem genesisStateV31_valid (cfg : BitsV31Config) (hcfg : ValidBitsV31Config cfg) :
    ValidBitsV31State (genesisStateV31 cfg) := by
  refine ⟨hcfg, trivial, ?_, Nat.le_refl 0, Nat.zero_le _, rfl,
    ⟨hcfg.lambdaValid.minLeBase, hcfg.lambdaValid.baseLeMax⟩⟩
  simp [genesisStateV31, balTotalSupply, outstandingSupplyV31, genesisSupplyG0V31]

/-- **Concrete Non-Vacuity Witness 1 (`testnet-2` v3.1 genesis):** `30T` cap, `25T = 20T + 5T`. -/
def defaultTestnet2V31GenesisState : BitsV31State := genesisStateV31 defaultTestnet2V31Config

theorem defaultTestnet2V31GenesisState_valid : ValidBitsV31State defaultTestnet2V31GenesisState :=
  genesisStateV31_valid defaultTestnet2V31Config defaultTestnet2V31Config_valid

/-- **Concrete Non-Vacuity Witness 2 (post-genesis non-lab payouts enabled).** -/
def defaultNonLabPostGenesisV31State : BitsV31State :=
  genesisStateV31 defaultNonLabPostGenesisV31Config

theorem defaultNonLabPostGenesisV31State_valid :
    ValidBitsV31State defaultNonLabPostGenesisV31State :=
  genesisStateV31_valid defaultNonLabPostGenesisV31Config defaultNonLabPostGenesisV31Config_valid

/-- Every consensus operation modeled in `BITS-ECONOMY-3.1`. -/
inductive BitsV31Op where
  | genesisDisburse (recipient amount : Nat)
  | endGenesisPhase
  | attestTier (actor : Nat) (tier : TrustTierV31) (version expiresAt hoursMilli : Nat)
  | freezeAccount (actor : Nat) (freeze : Bool) (version : Nat)
  | transfer (sender recipient gross : Nat) (hasFriendProof : Bool)
  | primaryPurchase (buyer developer amount : Nat)
  | secondaryTrade (seller buyer creator price royaltyBps : Nat)
  | supporterDonate (donor amount : Nat)
  | supporterWithdrawExecute (recipient amount approversCount executeAfterHeight : Nat)
  | requestRedemption (reqId requester amount : Nat)
  | settleRedemption (reqId : Nat)
  | settleWeek (totalActiveMilli dW : Nat) (payouts : List (Nat × Nat))
deriving DecidableEq, Repr

/-- Deterministic disposition mirroring `BitsEconomy31Error`. -/
inductive BitsV31Disposition where
  | admitted
  | rejectedPolicy
  | rejectedBalance
  | rejectedCap
deriving DecidableEq, Repr

/-- Deterministic fail-closed step function mirroring `BitsEconomyV31Ledger`. -/
def applyBitsV31Step (st : BitsV31State) (op : BitsV31Op) (h : Nat) :
    BitsV31Disposition × BitsV31State :=
  match op with
  | .genesisDisburse recipient amount =>
      if !st.genesisPhase ∨ amount = 0 ∨ st.genesisEventPoolBits < amount then
        (.rejectedPolicy, st)
      else
        let b1 := balSet st.balances recipient (balGet st.balances recipient + amount)
        (.admitted, {
          st with
          balances := b1
          genesisEventPoolBits := st.genesisEventPoolBits - amount
        })
  | .endGenesisPhase =>
      if !st.genesisPhase then
        (.rejectedPolicy, st)
      else
        (.admitted, { st with genesisPhase := false })
  | .attestTier actor tier version expiresAt hoursMilli =>
      let prev := tierRecGetV31 st.tiers actor
      if version = 0 ∨ version ≤ prev.attestationVersion ∨
          expiresAt ≤ h ∨ expiresAt > h + st.cfg.maxAttestationTtlBlocks then
        (.rejectedPolicy, st)
      else
        let tr : TierRecordV31 := {
          tier := tier
          attestationVersion := version
          expiresAtHeight := expiresAt
          playHoursMilli := hoursMilli
        }
        (.admitted, { st with tiers := tierRecSetV31 st.tiers actor tr })
  | .freezeAccount actor freeze version =>
      let prev := freezeGetV31 st.freezes actor
      if version = 0 ∨ version ≤ prev.freezeVersion then
        (.rejectedPolicy, st)
      else
        let fr : FreezeRecordV31 := { frozen := freeze, freezeVersion := version }
        (.admitted, { st with freezes := freezeSetV31 st.freezes actor fr })
  | .transfer sender recipient gross hasFriendProof =>
      if sender = recipient ∨ gross < st.cfg.minTransferGross ∨ isFrozenV31 st.freezes sender then
        (.rejectedPolicy, st)
      else
        match effectiveTierV31 st.tiers sender h with
        | .t0New => (.rejectedPolicy, st)
        | .t1Player =>
            if !hasFriendProof then
              (.rejectedPolicy, st)
            else if balGet st.balances sender < gross then
              (.rejectedBalance, st)
            else
              let tax := ceilBpsV3 gross st.cfg.transferTaxBps
              if tax = 0 ∨ tax ≥ gross then
                (.rejectedPolicy, st)
              else
                let net := gross - tax
                let b1 := balSet st.balances sender (balGet st.balances sender - gross)
                let b2 := balSet b1 recipient (balGet b1 recipient + net)
                (.admitted, {
                  st with
                  balances := b2
                  reserveBits := st.reserveBits + tax
                  currentWeekTaxInflow := st.currentWeekTaxInflow + tax
                })
        | .t2Trusted | .t3PayoutApproved =>
            if balGet st.balances sender < gross then
              (.rejectedBalance, st)
            else
              let tax := ceilBpsV3 gross st.cfg.transferTaxBps
              if tax = 0 ∨ tax ≥ gross then
                (.rejectedPolicy, st)
              else
                let net := gross - tax
                let b1 := balSet st.balances sender (balGet st.balances sender - gross)
                let b2 := balSet b1 recipient (balGet b1 recipient + net)
                (.admitted, {
                  st with
                  balances := b2
                  reserveBits := st.reserveBits + tax
                  currentWeekTaxInflow := st.currentWeekTaxInflow + tax
                })
  | .primaryPurchase buyer developer amount =>
      if amount = 0 ∨ isFrozenV31 st.freezes buyer then
        (.rejectedPolicy, st)
      else if balGet st.balances buyer < amount then
        (.rejectedBalance, st)
      else
        let devShare := floorBpsV3 amount st.cfg.purchaseCreatorBps
        let resFee := amount - devShare
        let b1 := balSet st.balances buyer (balGet st.balances buyer - amount)
        let b2 := balSet b1 developer (balGet b1 developer + devShare)
        (.admitted, {
          st with
          balances := b2
          reserveBits := st.reserveBits + resFee
          currentWeekTaxInflow := st.currentWeekTaxInflow + resFee
        })
  | .secondaryTrade seller buyer creator price royaltyBps =>
      if seller = buyer ∨ price = 0 ∨ royaltyBps > st.cfg.tradeMaxRoyaltyBps ∨
          isFrozenV31 st.freezes seller ∨ isFrozenV31 st.freezes buyer then
        (.rejectedPolicy, st)
      else if effectiveTierV31 st.tiers seller h = .t0New ∨
          effectiveTierV31 st.tiers seller h = .t1Player then
        (.rejectedPolicy, st)
      else if balGet st.balances buyer < price then
        (.rejectedBalance, st)
      else
        let royalty := floorBpsV3 price royaltyBps
        let resFee := ceilBpsV3 price st.cfg.tradeReserveBps
        if royalty + resFee ≥ price then
          (.rejectedPolicy, st)
        else
          let proceeds := price - royalty - resFee
          let b1 := balSet st.balances buyer (balGet st.balances buyer - price)
          let b2 := balSet b1 seller (balGet b1 seller + proceeds)
          let b3 := balSet b2 creator (balGet b2 creator + royalty)
          (.admitted, {
            st with
            balances := b3
            reserveBits := st.reserveBits + resFee
            currentWeekTaxInflow := st.currentWeekTaxInflow + resFee
          })
  | .supporterDonate donor amount =>
      if amount = 0 ∨ isFrozenV31 st.freezes donor then
        (.rejectedPolicy, st)
      else if balGet st.balances donor < amount then
        (.rejectedBalance, st)
      else
        let b1 := balSet st.balances donor (balGet st.balances donor - amount)
        (.admitted, {
          st with
          balances := b1
          supporterBits := st.supporterBits + amount
          supporterTotalGiven := st.supporterTotalGiven + amount
        })
  | .supporterWithdrawExecute recipient amount approversCount executeAfterHeight =>
      if amount = 0 ∨ approversCount < st.cfg.supporterMultisigThreshold ∨
          h < executeAfterHeight ∨
          st.supporterTotalWithdrawn + amount > st.supporterTotalGiven then
        (.rejectedPolicy, st)
      else if st.supporterBits < amount then
        (.rejectedBalance, st)
      else
        let b1 := balSet st.balances recipient (balGet st.balances recipient + amount)
        (.admitted, {
          st with
          balances := b1
          supporterBits := st.supporterBits - amount
          supporterTotalWithdrawn := st.supporterTotalWithdrawn + amount
        })
  | .requestRedemption reqId requester amount =>
      if st.cfg.lab ∨ st.genesisPhase ∨ !st.cfg.redemptionsEnabled ∨
          amount = 0 ∨ isFrozenV31 st.freezes requester ∨
          (findRedemptionV31 st.redemptions reqId).isSome then
        (.rejectedPolicy, st)
      else if effectiveTierV31 st.tiers requester h ≠ .t3PayoutApproved then
        (.rejectedPolicy, st)
      else if balGet st.balances requester < amount then
        (.rejectedBalance, st)
      else
        let b1 := balSet st.balances requester (balGet st.balances requester - amount)
        let entry : RedemptionEntryV31 := {
          reqId := reqId
          requester := requester
          amountBits := amount
          holdUntilHeight := h + st.cfg.redemptionHoldBlocks
        }
        (.admitted, {
          st with
          balances := b1
          payoutEscrowBits := st.payoutEscrowBits + amount
          redemptions := entry :: st.redemptions
        })
  | .settleRedemption reqId =>
      if st.cfg.lab ∨ st.genesisPhase ∨ !st.cfg.redemptionsEnabled then
        (.rejectedPolicy, st)
      else
        match findRedemptionV31 st.redemptions reqId with
        | none => (.rejectedPolicy, st)
        | some entry =>
            if h < entry.holdUntilHeight ∨ isFrozenV31 st.freezes entry.requester ∨
                st.payoutEscrowBits < entry.amountBits then
              (.rejectedPolicy, st)
            else
              let platFee := floorBpsV3 entry.amountBits st.cfg.devPayoutPlatformFeeBps
              let settledNet := entry.amountBits - platFee
              (.admitted, {
                st with
                payoutEscrowBits := st.payoutEscrowBits - entry.amountBits
                platformFeeBits := st.platformFeeBits + platFee
                reserveBits := st.reserveBits + settledNet
                redemptions := removeRedemptionV31 st.redemptions reqId
              })
  | .settleWeek totalActiveMilli dW payouts =>
      let nextWeek := st.weekIndex + 1
      let nextEmaInflow := updateEmaInflowV3 nextWeek st.emaInflow st.currentWeekTaxInflow
      let nextEmaNFast := updateEmaNFastV3 st.emaNSlow st.emaNFast totalActiveMilli
      let nextEmaNSlow := updateEmaNSlowV3 st.emaNSlow totalActiveMilli
      let curS := min (outstandingSupplyV31 st) st.cfg.capOutstandingBits
      let lamW := computeDynamicLambdaV31 st.reserveBits nextEmaInflow curS
        nextEmaNFast nextEmaNSlow st.lastLambdaBps st.cfg.lambdaCfg
      let effDW := effectiveWeeklyScheduleV3 nextWeek dW
      let headroom := expansionHeadroomV31 st.cfg
      let nextCumSched := min headroom (st.cumScheduledC + effDW)
      let allowA := nextCumSched - st.cumExpansionE
      let budgetB := floorBpsV3 st.reserveBits lamW
      let totalPaid := payoutListSum payouts
      let fromReserve := min budgetB totalPaid
      let fromFresh := totalPaid - fromReserve
      if fromFresh > allowA then
        (.rejectedCap, st)
      else
        let b1 := balCreditList st.balances payouts
        (.admitted, {
          st with
          weekIndex := nextWeek
          cumScheduledC := nextCumSched
          cumExpansionE := st.cumExpansionE + fromFresh
          balances := b1
          reserveBits := st.reserveBits - fromReserve
          currentWeekTaxInflow := 0
          emaInflow := nextEmaInflow
          emaNFast := nextEmaNFast
          emaNSlow := nextEmaNSlow
          lastLambdaBps := lamW
        })

/-- Fold `applyBitsV31Step` over an arbitrary finite sequence of `(op, height)` operations. -/
def applyBitsV31Block (st : BitsV31State) : List (BitsV31Op × Nat) → BitsV31State
  | [] => st
  | (op, h) :: rest => applyBitsV31Block (applyBitsV31Step st op h).2 rest

/-! ## Section 4: Master Conservation (`L2'`), Cap (`L3'`), and Atomic Rollback Proofs -/

/-- Constructive `min` upper bound lemma avoiding `omega` on `min` (zero `Classical.choice`). -/
private theorem min_le_both_bound (a b : Nat) : min a b ≤ a ∧ min a b ≤ b :=
  ⟨Nat.min_le_left a b, Nat.min_le_right a b⟩

/-- Constructive `a - (a - b) ≤ b` lemma avoiding `omega` on `min`. -/
private theorem nat_sub_sub_le (a b : Nat) : a - (a - b) ≤ b := by omega

/-- Constructive no-burn conservation + cap helper for `.settleWeek` (never exposes `min` to `omega`). -/
private theorem settleWeekV31_arith_helper
    (bal gPool sup plat pEsc prEsc res g0 cExp totalPaid fromRes fromFresh nextSched allowA : Nat)
    (hcons : bal + gPool + sup + plat + pEsc + prEsc + res = g0 + cExp)
    (hfromResLeRes : fromRes ≤ res)
    (hfromResLePaid : fromRes ≤ totalPaid)
    (hexpLeNextSched : cExp ≤ nextSched)
    (hallowDef : allowA = nextSched - cExp)
    (hfromFreshDef : fromFresh = totalPaid - fromRes)
    (hfromFreshLeAllow : fromFresh ≤ allowA) :
    (bal + totalPaid) + gPool + sup + plat + pEsc + prEsc + (res - fromRes) =
      g0 + (cExp + fromFresh) ∧
    cExp + fromFresh ≤ nextSched :=
  ⟨by omega, by omega⟩

/-- **Master Invariant Preservation Theorem (`L2'`, `L3'`, `L_supporter`):** every single step
    preserves exact no-burn conservation (`balances + pools + reserve = G_0 + cumExpansionE`),
    `S ≤ 30T`, `supporterExact`, and `lambda` bounds. -/
theorem applyBitsV31Step_preserves_valid (st : BitsV31State) (op : BitsV31Op) (h : Nat)
    (hv : ValidBitsV31State st) :
    ValidBitsV31State (applyBitsV31Step st op h).2 := by
  cases op with
  | genesisDisburse recipient amount =>
      unfold applyBitsV31Step; dsimp only
      split
      · exact hv
      · rename_i hok
        dsimp only
        have hnd := balSet_noDup st.balances recipient (balGet st.balances recipient + amount) hv.balNoDup
        have hsum := balTotalSupply_balSet st.balances recipient (balGet st.balances recipient + amount) hv.balNoDup
        have hcons := hv.conserved
        refine ⟨hv.cfgValid, hnd, ?_, hv.expLeSched, hv.schedLeHeadroom,
          hv.supporterExact, hv.lambdaInBounds⟩
        unfold outstandingSupplyV31 at *
        dsimp only at *
        omega
  | endGenesisPhase =>
      unfold applyBitsV31Step; dsimp only
      split
      · exact hv
      · exact ⟨hv.cfgValid, hv.balNoDup, hv.conserved, hv.expLeSched,
          hv.schedLeHeadroom, hv.supporterExact, hv.lambdaInBounds⟩
  | attestTier actor tier version expiresAt hoursMilli =>
      unfold applyBitsV31Step; dsimp only
      split
      · exact hv
      · exact ⟨hv.cfgValid, hv.balNoDup, hv.conserved, hv.expLeSched,
          hv.schedLeHeadroom, hv.supporterExact, hv.lambdaInBounds⟩
  | freezeAccount actor freeze version =>
      unfold applyBitsV31Step; dsimp only
      split
      · exact hv
      · exact ⟨hv.cfgValid, hv.balNoDup, hv.conserved, hv.expLeSched,
          hv.schedLeHeadroom, hv.supporterExact, hv.lambdaInBounds⟩
  | transfer sender recipient gross hasFriendProof =>
      unfold applyBitsV31Step; dsimp only
      split
      · exact hv
      · cases effectiveTierV31 st.tiers sender h with
        | t0New => exact hv
        | t1Player =>
            dsimp only
            split
            · exact hv
            · split
              · exact hv
              · split
                · exact hv
                · rename_i h1 h2 h3 h4
                  dsimp only
                  have hnd1 := balSet_noDup st.balances sender (balGet st.balances sender - gross) hv.balNoDup
                  have hnd2 := balSet_noDup (balSet st.balances sender (balGet st.balances sender - gross))
                    recipient (balGet (balSet st.balances sender (balGet st.balances sender - gross)) recipient +
                      (gross - ceilBpsV3 gross st.cfg.transferTaxBps)) hnd1
                  have hs1 := balTotalSupply_balSet st.balances sender (balGet st.balances sender - gross) hv.balNoDup
                  have hs2 := balTotalSupply_balSet (balSet st.balances sender (balGet st.balances sender - gross))
                    recipient (balGet (balSet st.balances sender (balGet st.balances sender - gross)) recipient +
                      (gross - ceilBpsV3 gross st.cfg.transferTaxBps)) hnd1
                  have hcons := hv.conserved
                  refine ⟨hv.cfgValid, hnd2, ?_, hv.expLeSched, hv.schedLeHeadroom,
                    hv.supporterExact, hv.lambdaInBounds⟩
                  unfold outstandingSupplyV31 at *; dsimp only at *; omega
        | t2Trusted =>
            dsimp only
            split
            · exact hv
            · split
              · exact hv
              · rename_i h1 h2 h3
                dsimp only
                have hnd1 := balSet_noDup st.balances sender (balGet st.balances sender - gross) hv.balNoDup
                have hnd2 := balSet_noDup (balSet st.balances sender (balGet st.balances sender - gross))
                  recipient (balGet (balSet st.balances sender (balGet st.balances sender - gross)) recipient +
                    (gross - ceilBpsV3 gross st.cfg.transferTaxBps)) hnd1
                have hs1 := balTotalSupply_balSet st.balances sender (balGet st.balances sender - gross) hv.balNoDup
                have hs2 := balTotalSupply_balSet (balSet st.balances sender (balGet st.balances sender - gross))
                  recipient (balGet (balSet st.balances sender (balGet st.balances sender - gross)) recipient +
                    (gross - ceilBpsV3 gross st.cfg.transferTaxBps)) hnd1
                have hcons := hv.conserved
                refine ⟨hv.cfgValid, hnd2, ?_, hv.expLeSched, hv.schedLeHeadroom,
                  hv.supporterExact, hv.lambdaInBounds⟩
                unfold outstandingSupplyV31 at *; dsimp only at *; omega
        | t3PayoutApproved =>
            dsimp only
            split
            · exact hv
            · split
              · exact hv
              · rename_i h1 h2 h3
                dsimp only
                have hnd1 := balSet_noDup st.balances sender (balGet st.balances sender - gross) hv.balNoDup
                have hnd2 := balSet_noDup (balSet st.balances sender (balGet st.balances sender - gross))
                  recipient (balGet (balSet st.balances sender (balGet st.balances sender - gross)) recipient +
                    (gross - ceilBpsV3 gross st.cfg.transferTaxBps)) hnd1
                have hs1 := balTotalSupply_balSet st.balances sender (balGet st.balances sender - gross) hv.balNoDup
                have hs2 := balTotalSupply_balSet (balSet st.balances sender (balGet st.balances sender - gross))
                  recipient (balGet (balSet st.balances sender (balGet st.balances sender - gross)) recipient +
                    (gross - ceilBpsV3 gross st.cfg.transferTaxBps)) hnd1
                have hcons := hv.conserved
                refine ⟨hv.cfgValid, hnd2, ?_, hv.expLeSched, hv.schedLeHeadroom,
                  hv.supporterExact, hv.lambdaInBounds⟩
                unfold outstandingSupplyV31 at *; dsimp only at *; omega
  | primaryPurchase buyer developer amount =>
      unfold applyBitsV31Step; dsimp only
      split
      · exact hv
      · split
        · exact hv
        · rename_i h1 h2
          dsimp only
          have hbps : st.cfg.purchaseCreatorBps ≤ bitsV3Bps := by
            have hs := hv.cfgValid.purchaseSplitSum; omega
          have hdevLe : floorBpsV3 amount st.cfg.purchaseCreatorBps ≤ amount :=
            floorBpsV3_le_self amount st.cfg.purchaseCreatorBps hbps
          have hnd1 := balSet_noDup st.balances buyer (balGet st.balances buyer - amount) hv.balNoDup
          have hnd2 := balSet_noDup (balSet st.balances buyer (balGet st.balances buyer - amount))
            developer (balGet (balSet st.balances buyer (balGet st.balances buyer - amount)) developer +
              floorBpsV3 amount st.cfg.purchaseCreatorBps) hnd1
          have hs1 := balTotalSupply_balSet st.balances buyer (balGet st.balances buyer - amount) hv.balNoDup
          have hs2 := balTotalSupply_balSet (balSet st.balances buyer (balGet st.balances buyer - amount))
            developer (balGet (balSet st.balances buyer (balGet st.balances buyer - amount)) developer +
              floorBpsV3 amount st.cfg.purchaseCreatorBps) hnd1
          have hcons := hv.conserved
          refine ⟨hv.cfgValid, hnd2, ?_, hv.expLeSched, hv.schedLeHeadroom,
            hv.supporterExact, hv.lambdaInBounds⟩
          unfold outstandingSupplyV31 at *; dsimp only at *; omega
  | secondaryTrade seller buyer creator price royaltyBps =>
      unfold applyBitsV31Step; dsimp only
      split
      · exact hv
      · split
        · exact hv
        · split
          · exact hv
          · split
            · exact hv
            · rename_i h1 h2 h3 h4
              dsimp only
              have hnd1 := balSet_noDup st.balances buyer (balGet st.balances buyer - price) hv.balNoDup
              have hnd2 := balSet_noDup (balSet st.balances buyer (balGet st.balances buyer - price))
                seller (balGet (balSet st.balances buyer (balGet st.balances buyer - price)) seller +
                  (price - floorBpsV3 price royaltyBps - ceilBpsV3 price st.cfg.tradeReserveBps)) hnd1
              have hnd3 := balSet_noDup
                (balSet (balSet st.balances buyer (balGet st.balances buyer - price))
                  seller (balGet (balSet st.balances buyer (balGet st.balances buyer - price)) seller +
                    (price - floorBpsV3 price royaltyBps - ceilBpsV3 price st.cfg.tradeReserveBps)))
                creator
                (balGet (balSet (balSet st.balances buyer (balGet st.balances buyer - price))
                  seller (balGet (balSet st.balances buyer (balGet st.balances buyer - price)) seller +
                    (price - floorBpsV3 price royaltyBps - ceilBpsV3 price st.cfg.tradeReserveBps)))
                  creator + floorBpsV3 price royaltyBps) hnd2
              have hs1 := balTotalSupply_balSet st.balances buyer (balGet st.balances buyer - price) hv.balNoDup
              have hs2 := balTotalSupply_balSet (balSet st.balances buyer (balGet st.balances buyer - price))
                seller (balGet (balSet st.balances buyer (balGet st.balances buyer - price)) seller +
                  (price - floorBpsV3 price royaltyBps - ceilBpsV3 price st.cfg.tradeReserveBps)) hnd1
              have hs3 := balTotalSupply_balSet
                (balSet (balSet st.balances buyer (balGet st.balances buyer - price))
                  seller (balGet (balSet st.balances buyer (balGet st.balances buyer - price)) seller +
                    (price - floorBpsV3 price royaltyBps - ceilBpsV3 price st.cfg.tradeReserveBps)))
                creator
                (balGet (balSet (balSet st.balances buyer (balGet st.balances buyer - price))
                  seller (balGet (balSet st.balances buyer (balGet st.balances buyer - price)) seller +
                    (price - floorBpsV3 price royaltyBps - ceilBpsV3 price st.cfg.tradeReserveBps)))
                  creator + floorBpsV3 price royaltyBps) hnd2
              have hcons := hv.conserved
              refine ⟨hv.cfgValid, hnd3, ?_, hv.expLeSched, hv.schedLeHeadroom,
                hv.supporterExact, hv.lambdaInBounds⟩
              unfold outstandingSupplyV31 at *; dsimp only at *; omega
  | supporterDonate donor amount =>
      unfold applyBitsV31Step; dsimp only
      split
      · exact hv
      · split
        · exact hv
        · rename_i h1 h2
          dsimp only
          have hnd := balSet_noDup st.balances donor (balGet st.balances donor - amount) hv.balNoDup
          have hs := balTotalSupply_balSet st.balances donor (balGet st.balances donor - amount) hv.balNoDup
          have hcons := hv.conserved
          have hsup := hv.supporterExact
          refine ⟨hv.cfgValid, hnd, ?_, hv.expLeSched, hv.schedLeHeadroom,
            ?_, hv.lambdaInBounds⟩
          · unfold outstandingSupplyV31 at *; dsimp only at *; omega
          · dsimp only; omega
  | supporterWithdrawExecute recipient amount approversCount executeAfterHeight =>
      unfold applyBitsV31Step; dsimp only
      split
      · exact hv
      · split
        · exact hv
        · rename_i h1 h2
          dsimp only
          have hnd := balSet_noDup st.balances recipient (balGet st.balances recipient + amount) hv.balNoDup
          have hs := balTotalSupply_balSet st.balances recipient (balGet st.balances recipient + amount) hv.balNoDup
          have hcons := hv.conserved
          have hsup := hv.supporterExact
          refine ⟨hv.cfgValid, hnd, ?_, hv.expLeSched, hv.schedLeHeadroom,
            ?_, hv.lambdaInBounds⟩
          · unfold outstandingSupplyV31 at *; dsimp only at *; omega
          · dsimp only; omega
  | requestRedemption reqId requester amount =>
      unfold applyBitsV31Step; dsimp only
      split
      · exact hv
      · split
        · exact hv
        · split
          · exact hv
          · rename_i h1 h2 h3
            dsimp only
            have hnd := balSet_noDup st.balances requester (balGet st.balances requester - amount) hv.balNoDup
            have hs := balTotalSupply_balSet st.balances requester (balGet st.balances requester - amount) hv.balNoDup
            have hcons := hv.conserved
            refine ⟨hv.cfgValid, hnd, ?_, hv.expLeSched, hv.schedLeHeadroom,
              hv.supporterExact, hv.lambdaInBounds⟩
            unfold outstandingSupplyV31 at *; dsimp only at *; omega
  | settleRedemption reqId =>
      unfold applyBitsV31Step; dsimp only
      split
      · exact hv
      · cases findRedemptionV31 st.redemptions reqId with
        | none => exact hv
        | some entry =>
            dsimp only
            split
            · exact hv
            · rename_i h1 h2
              dsimp only
              have hfeeLe : floorBpsV3 entry.amountBits st.cfg.devPayoutPlatformFeeBps ≤ entry.amountBits :=
                floorBpsV3_le_self entry.amountBits st.cfg.devPayoutPlatformFeeBps hv.cfgValid.devPayoutFeeLeBps
              have hcons := hv.conserved
              refine ⟨hv.cfgValid, hv.balNoDup, ?_, hv.expLeSched, hv.schedLeHeadroom,
                hv.supporterExact, hv.lambdaInBounds⟩
              unfold outstandingSupplyV31 at *; dsimp only at *; omega
  | settleWeek totalActiveMilli dW payouts =>
      unfold applyBitsV31Step; dsimp only
      split
      · exact hv
      · rename_i hallow
        dsimp only
        let nextWeek := st.weekIndex + 1
        let nextEmaInflow := updateEmaInflowV3 nextWeek st.emaInflow st.currentWeekTaxInflow
        let nextEmaNFast := updateEmaNFastV3 st.emaNSlow st.emaNFast totalActiveMilli
        let nextEmaNSlow := updateEmaNSlowV3 st.emaNSlow totalActiveMilli
        let curS := min (outstandingSupplyV31 st) st.cfg.capOutstandingBits
        let lamW := computeDynamicLambdaV31 st.reserveBits nextEmaInflow curS
          nextEmaNFast nextEmaNSlow st.lastLambdaBps st.cfg.lambdaCfg
        let effDW := effectiveWeeklyScheduleV3 nextWeek dW
        let headroom := expansionHeadroomV31 st.cfg
        let nextCumSched := min headroom (st.cumScheduledC + effDW)
        let allowA := nextCumSched - st.cumExpansionE
        let budgetB := floorBpsV3 st.reserveBits lamW
        let totalPaid := payoutListSum payouts
        let fromReserve := min budgetB totalPaid
        let fromFresh := totalPaid - fromReserve
        have hlamB := dynamicLambdaV31_in_bounds st.reserveBits nextEmaInflow curS
          nextEmaNFast nextEmaNSlow st.lastLambdaBps st.cfg.lambdaCfg lambdaDeadbandBpsV31 hv.cfgValid.lambdaValid hv.lambdaInBounds
        have hlamLeBps : lamW ≤ bitsV3Bps := Nat.le_trans hlamB.2 hv.cfgValid.lambdaValid.maxLeBps
        have hbudgetLe : budgetB ≤ st.reserveBits := floorBpsV3_le_self st.reserveBits lamW hlamLeBps
        have hfromResB := min_le_both_bound budgetB totalPaid
        have hfromResLeRes : fromReserve ≤ st.reserveBits := Nat.le_trans hfromResB.1 hbudgetLe
        have hfromResLePaid : fromReserve ≤ totalPaid := hfromResB.2
        have hschedB := min_le_both_bound headroom (st.cumScheduledC + effDW)
        have hschedLeHead : nextCumSched ≤ headroom := hschedB.1
        have hexpLeNextSched : st.cumExpansionE ≤ nextCumSched :=
          Nat.le_min.2 ⟨Nat.le_trans hv.expLeSched hv.schedLeHeadroom,
            Nat.le_trans hv.expLeSched (Nat.le_add_right _ _)⟩
        have hfromFreshLeA : fromFresh ≤ allowA := Nat.le_of_not_lt hallow
        have hnd' := balCreditList_noDup st.balances payouts hv.balNoDup
        have hsum' := balCreditList_totalSupply st.balances payouts hv.balNoDup
        have harith := settleWeekV31_arith_helper
          (balTotalSupply st.balances) st.genesisEventPoolBits st.supporterBits
          st.platformFeeBits st.payoutEscrowBits st.prizeEscrowBits st.reserveBits
          (genesisSupplyG0V31 st.cfg) st.cumExpansionE
          totalPaid fromReserve fromFresh nextCumSched allowA
          hv.conserved hfromResLeRes hfromResLePaid hexpLeNextSched rfl rfl hfromFreshLeA
        refine ⟨hv.cfgValid, hnd', ?_, harith.2, hschedLeHead,
          hv.supporterExact, hlamB⟩
        unfold outstandingSupplyV31
        dsimp only
        rw [hsum']
        exact harith.1

/-- Induction over arbitrary finite blocks of `BITS-ECONOMY-3.1` transactions & weekly settlements. -/
theorem applyBitsV31Block_preserves_valid (st : BitsV31State) (ops : List (BitsV31Op × Nat))
    (hv : ValidBitsV31State st) :
    ValidBitsV31State (applyBitsV31Block st ops) := by
  induction ops generalizing st with
  | nil => exact hv
  | cons hd tl ih =>
      rcases hd with ⟨op, h⟩
      exact ih _ (applyBitsV31Step_preserves_valid st op h hv)

/-- **Hard `30T` Outstanding Cap Over Arbitrary Blocks (`L3'`):** no finite block sequence can ever
    drive `outstandingSupplyV31` above `capOutstandingBits`. -/
theorem applyBitsV31Block_outstanding_le_cap (st : BitsV31State) (ops : List (BitsV31Op × Nat))
    (hv : ValidBitsV31State st) :
    outstandingSupplyV31 (applyBitsV31Block st ops) ≤ st.cfg.capOutstandingBits := by
  have hvalid := applyBitsV31Block_preserves_valid st ops hv
  have hcfg : (applyBitsV31Block st ops).cfg = st.cfg := by
    induction ops generalizing st with
    | nil => rfl
    | cons hd tl ih =>
        rcases hd with ⟨op, h⟩
        have hstepCfg : (applyBitsV31Step st op h).2.cfg = st.cfg := by
          cases op with
          | genesisDisburse _ _ => unfold applyBitsV31Step; dsimp only; split <;> rfl
          | endGenesisPhase => unfold applyBitsV31Step; dsimp only; split <;> rfl
          | attestTier _ _ _ _ _ => unfold applyBitsV31Step; dsimp only; split <;> rfl
          | freezeAccount _ _ _ => unfold applyBitsV31Step; dsimp only; split <;> rfl
          | transfer _ _ _ _ =>
              unfold applyBitsV31Step; dsimp only; split
              · rfl
              · cases effectiveTierV31 st.tiers _ h
                · rfl
                · dsimp only; split
                  · rfl
                  · split
                    · rfl
                    · split <;> rfl
                · dsimp only; split
                  · rfl
                  · split <;> rfl
                · dsimp only; split
                  · rfl
                  · split <;> rfl
          | primaryPurchase _ _ _ =>
              unfold applyBitsV31Step; dsimp only; split
              · rfl
              · split <;> rfl
          | secondaryTrade _ _ _ _ _ =>
              unfold applyBitsV31Step; dsimp only; split
              · rfl
              · split
                · rfl
                · split
                  · rfl
                  · split <;> rfl
          | supporterDonate _ _ =>
              unfold applyBitsV31Step; dsimp only; split
              · rfl
              · split <;> rfl
          | supporterWithdrawExecute _ _ _ _ =>
              unfold applyBitsV31Step; dsimp only; split
              · rfl
              · split <;> rfl
          | requestRedemption _ _ _ =>
              unfold applyBitsV31Step; dsimp only; split
              · rfl
              · split
                · rfl
                · split <;> rfl
          | settleRedemption _ =>
              unfold applyBitsV31Step; dsimp only; split
              · rfl
              · cases findRedemptionV31 st.redemptions _ with
                | none => rfl
                | some _ => dsimp only; split <;> rfl
          | settleWeek _ _ _ => unfold applyBitsV31Step; dsimp only; split <;> rfl
        dsimp only [applyBitsV31Block]
        rw [ih (applyBitsV31Step st op h).2 (applyBitsV31Step_preserves_valid st op h hv) hvalid, hstepCfg]
  have hcap := validStateV31_outstanding_le_cap _ hvalid
  rw [hcfg] at hcap
  exact hcap

/-- **Post-Cap Permanent Zero-Mint Theorem (`L3'` — NO BURNS, EVER):** once the `5T` expansion
    headroom is filled (`cumExpansionE = expansionHeadroomV31`), weekly settlement mints ZERO
    fresh Bits permanently (`cumExpansionE` and `outstandingSupplyV31` are frozen forever). -/
theorem settleWeekV31_postCap_zero_mint (st : BitsV31State)
    (totalActiveMilli dW h : Nat) (payouts : List (Nat × Nat))
    (hAtCap : st.cumExpansionE = expansionHeadroomV31 st.cfg) :
    let st' := (applyBitsV31Step st (.settleWeek totalActiveMilli dW payouts) h).2
    st'.cumExpansionE = st.cumExpansionE ∧
      outstandingSupplyV31 st' = outstandingSupplyV31 st := by
  dsimp only
  unfold applyBitsV31Step
  dsimp only
  split
  · exact ⟨rfl, rfl⟩
  · rename_i hallow
    dsimp only
    let nextWeek := st.weekIndex + 1
    let effDW := effectiveWeeklyScheduleV3 nextWeek dW
    let headroom := expansionHeadroomV31 st.cfg
    let nextCumSched := min headroom (st.cumScheduledC + effDW)
    let allowA := nextCumSched - st.cumExpansionE
    have hschedLe : nextCumSched ≤ headroom := Nat.min_le_left _ _
    have hschedLeExp : nextCumSched ≤ st.cumExpansionE := by rw [hAtCap]; exact hschedLe
    have hallowZero : allowA = 0 := Nat.sub_eq_zero_of_le hschedLeExp
    have hfreshLe :
        payoutListSum payouts -
          min (floorBpsV3 st.reserveBits
            (computeDynamicLambdaV31 st.reserveBits
              (updateEmaInflowV3 nextWeek st.emaInflow st.currentWeekTaxInflow)
              (min (outstandingSupplyV31 st) st.cfg.capOutstandingBits)
              (updateEmaNFastV3 st.emaNSlow st.emaNFast totalActiveMilli)
              (updateEmaNSlowV3 st.emaNSlow totalActiveMilli)
              st.lastLambdaBps st.cfg.lambdaCfg))
            (payoutListSum payouts) ≤ allowA := Nat.le_of_not_lt hallow
    rw [hallowZero] at hfreshLe
    have hfreshZero :
        payoutListSum payouts -
          min (floorBpsV3 st.reserveBits
            (computeDynamicLambdaV31 st.reserveBits
              (updateEmaInflowV3 nextWeek st.emaInflow st.currentWeekTaxInflow)
              (min (outstandingSupplyV31 st) st.cfg.capOutstandingBits)
              (updateEmaNFastV3 st.emaNSlow st.emaNFast totalActiveMilli)
              (updateEmaNSlowV3 st.emaNSlow totalActiveMilli)
              st.lastLambdaBps st.cfg.lambdaCfg))
            (payoutListSum payouts) = 0 := Nat.eq_zero_of_le_zero hfreshLe
    have hexpEq : st.cumExpansionE +
        (payoutListSum payouts -
          min (floorBpsV3 st.reserveBits
            (computeDynamicLambdaV31 st.reserveBits
              (updateEmaInflowV3 nextWeek st.emaInflow st.currentWeekTaxInflow)
              (min (outstandingSupplyV31 st) st.cfg.capOutstandingBits)
              (updateEmaNFastV3 st.emaNSlow st.emaNFast totalActiveMilli)
              (updateEmaNSlowV3 st.emaNSlow totalActiveMilli)
              st.lastLambdaBps st.cfg.lambdaCfg))
            (payoutListSum payouts)) = st.cumExpansionE := by
      rw [hfreshZero, Nat.add_zero]
    refine ⟨hexpEq, ?_⟩
    exact congrArg (genesisSupplyG0V31 st.cfg + ·) hexpEq

/-- **Step-Function Negative Control (`L3'`):** `.settleWeek` explicitly rejects any payout list
    requiring `fromFresh > allowA` with `.rejectedCap` and unchanged state. -/
theorem settleWeekV31_rejects_minting_past_cap (st : BitsV31State)
    (totalActiveMilli dW h : Nat) (payouts : List (Nat × Nat))
    (hexceed :
      let nextWeek := st.weekIndex + 1
      let nextEmaInflow := updateEmaInflowV3 nextWeek st.emaInflow st.currentWeekTaxInflow
      let nextEmaNFast := updateEmaNFastV3 st.emaNSlow st.emaNFast totalActiveMilli
      let nextEmaNSlow := updateEmaNSlowV3 st.emaNSlow totalActiveMilli
      let curS := min (outstandingSupplyV31 st) st.cfg.capOutstandingBits
      let lamW := computeDynamicLambdaV31 st.reserveBits nextEmaInflow curS
        nextEmaNFast nextEmaNSlow st.lastLambdaBps st.cfg.lambdaCfg
      let effDW := effectiveWeeklyScheduleV3 nextWeek dW
      let allowA := min (expansionHeadroomV31 st.cfg) (st.cumScheduledC + effDW) - st.cumExpansionE
      let budgetB := floorBpsV3 st.reserveBits lamW
      let totalPaid := payoutListSum payouts
      totalPaid - min budgetB totalPaid > allowA) :
    applyBitsV31Step st (.settleWeek totalActiveMilli dW payouts) h = (.rejectedCap, st) := by
  unfold applyBitsV31Step
  dsimp only at hexceed ⊢
  rw [if_pos hexceed]

/-- **Atomic Rejection Rollback Theorem:** any non-admitted v3.1 step leaves `BitsV31State`
    bit-for-bit unchanged. -/
theorem applyBitsV31Step_rollback_on_reject (st : BitsV31State) (op : BitsV31Op) (h : Nat) :
    (applyBitsV31Step st op h).1 ≠ .admitted → (applyBitsV31Step st op h).2 = st := by
  cases op with
  | genesisDisburse _ _ =>
      unfold applyBitsV31Step; dsimp only; split
      · intro _; rfl
      · intro hr; exact False.elim (hr rfl)
  | endGenesisPhase =>
      unfold applyBitsV31Step; dsimp only; split
      · intro _; rfl
      · intro hr; exact False.elim (hr rfl)
  | attestTier _ _ _ _ _ =>
      unfold applyBitsV31Step; dsimp only; split
      · intro _; rfl
      · intro hr; exact False.elim (hr rfl)
  | freezeAccount _ _ _ =>
      unfold applyBitsV31Step; dsimp only; split
      · intro _; rfl
      · intro hr; exact False.elim (hr rfl)
  | transfer _ _ _ _ =>
      unfold applyBitsV31Step; dsimp only; split
      · intro _; rfl
      · cases effectiveTierV31 st.tiers _ h <;> dsimp only
        · intro _; rfl
        · split; · intro _; rfl
          split; · intro _; rfl
          split; · intro _; rfl
          · intro hr; exact False.elim (hr rfl)
        · split; · intro _; rfl
          split; · intro _; rfl
          · intro hr; exact False.elim (hr rfl)
        · split; · intro _; rfl
          split; · intro _; rfl
          · intro hr; exact False.elim (hr rfl)
  | primaryPurchase _ _ _ =>
      unfold applyBitsV31Step; dsimp only; split
      · intro _; rfl
      · split
        · intro _; rfl
        · intro hr; exact False.elim (hr rfl)
  | secondaryTrade _ _ _ _ _ =>
      unfold applyBitsV31Step; dsimp only; split
      · intro _; rfl
      · split; · intro _; rfl
        split; · intro _; rfl
        split; · intro _; rfl
        · intro hr; exact False.elim (hr rfl)
  | supporterDonate _ _ =>
      unfold applyBitsV31Step; dsimp only; split
      · intro _; rfl
      · split; · intro _; rfl
        · intro hr; exact False.elim (hr rfl)
  | supporterWithdrawExecute _ _ _ _ =>
      unfold applyBitsV31Step; dsimp only; split
      · intro _; rfl
      · split; · intro _; rfl
        · intro hr; exact False.elim (hr rfl)
  | requestRedemption _ _ _ =>
      unfold applyBitsV31Step; dsimp only; split
      · intro _; rfl
      · split; · intro _; rfl
        split; · intro _; rfl
        · intro hr; exact False.elim (hr rfl)
  | settleRedemption _ =>
      unfold applyBitsV31Step; dsimp only; split
      · intro _; rfl
      · cases findRedemptionV31 st.redemptions _ with
        | none => intro _; rfl
        | some _ =>
            dsimp only; split
            · intro _; rfl
            · intro hr; exact False.elim (hr rfl)
  | settleWeek _ _ _ =>
      unfold applyBitsV31Step; dsimp only; split
      · intro _; rfl
      · intro hr; exact False.elim (hr rfl)

/-! ## Section 5: `L4` Keyless Reserve Purity, `L_supporter` & `B2` Developer Primary Revenue -/

/-- **`L4` Key-Less Reserve Purity:** no non-settlement operation in `BITS-ECONOMY-3.1` can EVER
    decrease `reserveBits`. -/
theorem keylessReserveV31_non_settlement_never_decreases (st : BitsV31State) (op : BitsV31Op) (h : Nat)
    (hNonSettle : ∀ n d ps, op ≠ .settleWeek n d ps) :
    st.reserveBits ≤ (applyBitsV31Step st op h).2.reserveBits := by
  cases op with
  | genesisDisburse _ _ =>
      unfold applyBitsV31Step; dsimp only; split <;> exact Nat.le_refl _
  | endGenesisPhase =>
      unfold applyBitsV31Step; dsimp only; split <;> exact Nat.le_refl _
  | attestTier _ _ _ _ _ =>
      unfold applyBitsV31Step; dsimp only; split <;> exact Nat.le_refl _
  | freezeAccount _ _ _ =>
      unfold applyBitsV31Step; dsimp only; split <;> exact Nat.le_refl _
  | transfer _ _ _ _ =>
      unfold applyBitsV31Step; dsimp only; split
      · exact Nat.le_refl _
      · cases effectiveTierV31 st.tiers _ h <;> dsimp only
        · exact Nat.le_refl _
        · split; · exact Nat.le_refl _
          split; · exact Nat.le_refl _
          split; · exact Nat.le_refl _
          · exact Nat.le_add_right _ _
        · split; · exact Nat.le_refl _
          split; · exact Nat.le_refl _
          · exact Nat.le_add_right _ _
        · split; · exact Nat.le_refl _
          split; · exact Nat.le_refl _
          · exact Nat.le_add_right _ _
  | primaryPurchase _ _ _ =>
      unfold applyBitsV31Step; dsimp only; split
      · exact Nat.le_refl _
      · split; · exact Nat.le_refl _
        · exact Nat.le_add_right _ _
  | secondaryTrade _ _ _ _ _ =>
      unfold applyBitsV31Step; dsimp only; split
      · exact Nat.le_refl _
      · split; · exact Nat.le_refl _
        split; · exact Nat.le_refl _
        split; · exact Nat.le_refl _
        · exact Nat.le_add_right _ _
  | supporterDonate _ _ =>
      unfold applyBitsV31Step; dsimp only; split
      · exact Nat.le_refl _
      · split <;> exact Nat.le_refl _
  | supporterWithdrawExecute _ _ _ _ =>
      unfold applyBitsV31Step; dsimp only; split
      · exact Nat.le_refl _
      · split <;> exact Nat.le_refl _
  | requestRedemption _ _ _ =>
      unfold applyBitsV31Step; dsimp only; split
      · exact Nat.le_refl _
      · split; · exact Nat.le_refl _
        split <;> exact Nat.le_refl _
  | settleRedemption _ =>
      unfold applyBitsV31Step; dsimp only; split
      · exact Nat.le_refl _
      · cases findRedemptionV31 st.redemptions _ with
        | none => exact Nat.le_refl _
        | some _ =>
            dsimp only; split
            · exact Nat.le_refl _
            · exact Nat.le_add_right _ _
  | settleWeek n d ps =>
      exact False.elim (hNonSettle n d ps rfl)

/-- Weekly settlement reserve draw is bounded by `floorBpsV3 st.reserveBits lamW`. -/
theorem keylessReserveV31_settleWeek_draw_bounded (st : BitsV31State)
    (totalActiveMilli dW h : Nat) (payouts : List (Nat × Nat)) :
    let nextWeek := st.weekIndex + 1
    let lamW := computeDynamicLambdaV31 st.reserveBits
      (updateEmaInflowV3 nextWeek st.emaInflow st.currentWeekTaxInflow)
      (min (outstandingSupplyV31 st) st.cfg.capOutstandingBits)
      (updateEmaNFastV3 st.emaNSlow st.emaNFast totalActiveMilli)
      (updateEmaNSlowV3 st.emaNSlow totalActiveMilli)
      st.lastLambdaBps st.cfg.lambdaCfg
    st.reserveBits - (applyBitsV31Step st (.settleWeek totalActiveMilli dW payouts) h).2.reserveBits ≤
      floorBpsV3 st.reserveBits lamW := by
  dsimp only
  unfold applyBitsV31Step; dsimp only
  split
  · simp
  · dsimp only
    exact Nat.le_trans (nat_sub_sub_le _ _) (Nat.min_le_left _ _)

/-- **State-Derived EMA & `lambda_w` Theorem:** on every admitted `.settleWeek`, `lastLambdaBps`
    is determined purely from on-chain state EMAs & supply (`curS = min S CAP`). -/
theorem settleWeekV31_lambda_derived_from_state (st : BitsV31State)
    (totalActiveMilli dW h : Nat) (payouts : List (Nat × Nat))
    (hadmit : (applyBitsV31Step st (.settleWeek totalActiveMilli dW payouts) h).1 = .admitted) :
    let nextWeek := st.weekIndex + 1
    (applyBitsV31Step st (.settleWeek totalActiveMilli dW payouts) h).2.lastLambdaBps =
      computeDynamicLambdaV31 st.reserveBits
        (updateEmaInflowV3 nextWeek st.emaInflow st.currentWeekTaxInflow)
        (min (outstandingSupplyV31 st) st.cfg.capOutstandingBits)
        (updateEmaNFastV3 st.emaNSlow st.emaNFast totalActiveMilli)
        (updateEmaNSlowV3 st.emaNSlow totalActiveMilli)
        st.lastLambdaBps st.cfg.lambdaCfg := by
  unfold applyBitsV31Step at hadmit ⊢
  dsimp only at hadmit ⊢
  split at hadmit
  · cases hadmit
  · rename_i hok
    rw [if_neg hok]

/-- **`L_supporter` Reserve Isolation:** supporter withdrawals NEVER touch `reserveBits`. -/
theorem supporterWithdraw_never_touches_reserve (st : BitsV31State)
    (recipient amount approversCount executeAfterHeight h : Nat) :
    (applyBitsV31Step st (.supporterWithdrawExecute recipient amount approversCount executeAfterHeight) h).2.reserveBits =
      st.reserveBits := by
  unfold applyBitsV31Step; dsimp only
  split
  · rfl
  · split <;> rfl

/-- **`L_supporter` Cap Enforcement Over Arbitrary Blocks:** `withdrawn ≤ given` holds forever. -/
theorem applyBitsV31Block_supporter_bounded (st : BitsV31State) (ops : List (BitsV31Op × Nat))
    (hv : ValidBitsV31State st) :
    (applyBitsV31Block st ops).supporterTotalWithdrawn ≤ (applyBitsV31Block st ops).supporterTotalGiven :=
  validStateV31_supporter_bounded _ (applyBitsV31Block_preserves_valid st ops hv)

/-- Attempting to withdraw more than `supporterTotalGiven` is unconditionally rejected. -/
theorem supporterWithdraw_forbids_over_withdrawal (st : BitsV31State)
    (recipient amount approversCount executeAfterHeight h : Nat)
    (hover : st.supporterTotalWithdrawn + amount > st.supporterTotalGiven) :
    applyBitsV31Step st (.supporterWithdrawExecute recipient amount approversCount executeAfterHeight) h =
      (.rejectedPolicy, st) := by
  unfold applyBitsV31Step; dsimp only
  rw [if_pos (Or.inr (Or.inr (Or.inr hover)))]

/-- Executing before the `72 h` public timelock elapses is unconditionally rejected. -/
theorem supporterWithdraw_forbids_early_timelock (st : BitsV31State)
    (recipient amount approversCount executeAfterHeight h : Nat)
    (hearly : h < executeAfterHeight) :
    applyBitsV31Step st (.supporterWithdrawExecute recipient amount approversCount executeAfterHeight) h =
      (.rejectedPolicy, st) := by
  unfold applyBitsV31Step; dsimp only
  rw [if_pos (Or.inr (Or.inr (Or.inl hearly)))]

/-- Executing below the `2-of-3` multisig threshold is unconditionally rejected. -/
theorem supporterWithdraw_forbids_insufficient_multisig (st : BitsV31State)
    (recipient amount approversCount executeAfterHeight h : Nat)
    (hlow : approversCount < st.cfg.supporterMultisigThreshold) :
    applyBitsV31Step st (.supporterWithdrawExecute recipient amount approversCount executeAfterHeight) h =
      (.rejectedPolicy, st) := by
  unfold applyBitsV31Step; dsimp only
  rw [if_pos (Or.inr (Or.inl hlow))]

/-- **`B2` `100%` Primary Developer Revenue:** when `purchaseCreatorBps = 10_000`, `100%` of the
    purchase goes to the developer and `0` to `reserveBits`. -/
theorem primaryPurchase_100pct_to_developer_default (amount : Nat) :
    floorBpsV3 amount 10000 = amount ∧ amount - floorBpsV3 amount 10000 = 0 := by
  have heq : floorBpsV3 amount 10000 = amount := by
    unfold floorBpsV3 bitsV3Bps
    exact Nat.mul_div_cancel amount (by decide : 0 < 10000)
  exact ⟨heq, by omega⟩

/-! ## Section 6: `B4` `genesis_phase` & `lab` Payout Guards (Closing Part A A4/A6) -/

theorem genesisPhase_forbids_redemption_request (st : BitsV31State)
    (reqId requester amount h : Nat) (hgen : st.genesisPhase = true) :
    applyBitsV31Step st (.requestRedemption reqId requester amount) h = (.rejectedPolicy, st) := by
  unfold applyBitsV31Step; dsimp only
  rw [if_pos (Or.inr (Or.inl hgen))]

theorem genesisPhase_forbids_redemption_settlement (st : BitsV31State)
    (reqId h : Nat) (hgen : st.genesisPhase = true) :
    applyBitsV31Step st (.settleRedemption reqId) h = (.rejectedPolicy, st) := by
  unfold applyBitsV31Step; dsimp only
  rw [if_pos (Or.inr (Or.inl hgen))]

theorem lab_forbids_redemption_request_v31 (st : BitsV31State)
    (reqId requester amount h : Nat) (hlab : st.cfg.lab = true) :
    applyBitsV31Step st (.requestRedemption reqId requester amount) h = (.rejectedPolicy, st) := by
  unfold applyBitsV31Step; dsimp only
  rw [if_pos (Or.inl hlab)]

theorem lab_forbids_redemption_settlement_v31 (st : BitsV31State)
    (reqId h : Nat) (hlab : st.cfg.lab = true) :
    applyBitsV31Step st (.settleRedemption reqId) h = (.rejectedPolicy, st) := by
  unfold applyBitsV31Step; dsimp only
  rw [if_pos (Or.inl hlab)]

theorem redemptionsDisabled_forbids_redemption_settlement_v31 (st : BitsV31State)
    (reqId h : Nat) (hdis : st.cfg.redemptionsEnabled = false) :
    applyBitsV31Step st (.settleRedemption reqId) h = (.rejectedPolicy, st) := by
  unfold applyBitsV31Step; dsimp only
  have hneg : (!st.cfg.redemptionsEnabled) = true := by simp [hdis]
  rw [if_pos (Or.inr (Or.inr hneg))]

/-! ## Section 7: `B5` Age-Neutral Trust Tiers (`T0..T3`, Expiry, Immediate Version Downgrade) & `B6` Zero-Confiscation Freeze -/

/-- `T0` accounts are unconditionally blocked from outbound P2P transfers. -/
theorem tier0_send_blocked (st : BitsV31State) (sender recipient gross h : Nat) (fp : Bool)
    (ht0 : effectiveTierV31 st.tiers sender h = .t0New) :
    applyBitsV31Step st (.transfer sender recipient gross fp) h = (.rejectedPolicy, st) := by
  unfold applyBitsV31Step; dsimp only
  split
  · rfl
  · rw [ht0]

/-- An expired `0x33` attestation (`h > expiresAtHeight`) fails closed to `T0` and blocks P2P sends. -/
theorem expired_tier_blocks_send (st : BitsV31State) (sender recipient gross h : Nat) (fp : Bool)
    (hexp : (tierRecGetV31 st.tiers sender).expiresAtHeight < h) :
    applyBitsV31Step st (.transfer sender recipient gross fp) h = (.rejectedPolicy, st) := by
  have ht0 : effectiveTierV31 st.tiers sender h = .t0New := by
    unfold effectiveTierV31
    have hnot : ¬ ((tierRecGetV31 st.tiers sender).expiresAtHeight > 0 ∧
        h ≤ (tierRecGetV31 st.tiers sender).expiresAtHeight) := by omega
    rw [if_neg hnot]
  exact tier0_send_blocked st sender recipient gross h fp ht0

/-- **Immediate Post-Flag Downgrade Theorem (`B5`):** a `0x33` attestation to `T0` with a strictly
    higher `attestationVersion` and valid TTL is admitted and immediately drops the actor's
    effective tier to `T0` at height `h`, blocking P2P sends without waiting for prior expiry. -/
theorem higher_version_attestation_downgrades_immediately (st : BitsV31State)
    (actor recipient gross version expiresAt hoursMilli h : Nat) (fp : Bool)
    (hverPos : 0 < version)
    (hverGt : (tierRecGetV31 st.tiers actor).attestationVersion < version)
    (hexpGt : h < expiresAt)
    (hexpTtl : expiresAt ≤ h + st.cfg.maxAttestationTtlBlocks) :
    let res := applyBitsV31Step st (.attestTier actor .t0New version expiresAt hoursMilli) h
    res.1 = .admitted ∧
      effectiveTierV31 res.2.tiers actor h = .t0New ∧
      applyBitsV31Step res.2 (.transfer actor recipient gross fp) h = (.rejectedPolicy, res.2) := by
  dsimp only
  have hcond : ¬ (version = 0 ∨ version ≤ (tierRecGetV31 st.tiers actor).attestationVersion ∨
      expiresAt ≤ h ∨ expiresAt > h + st.cfg.maxAttestationTtlBlocks) := by omega
  have hstep : applyBitsV31Step st (.attestTier actor .t0New version expiresAt hoursMilli) h =
      (.admitted, {
        st with
        tiers := tierRecSetV31 st.tiers actor {
          tier := .t0New
          attestationVersion := version
          expiresAtHeight := expiresAt
          playHoursMilli := hoursMilli
        }
      }) := by
    unfold applyBitsV31Step; dsimp only; rw [if_neg hcond]
  rw [hstep]
  dsimp only
  have ht0 : effectiveTierV31
      (tierRecSetV31 st.tiers actor {
        tier := .t0New
        attestationVersion := version
        expiresAtHeight := expiresAt
        playHoursMilli := hoursMilli
      }) actor h = .t0New := by
    unfold effectiveTierV31
    rw [tierRecGetV31_set_self]
    dsimp only
    split <;> rfl
  refine ⟨rfl, ht0, tier0_send_blocked _ actor recipient gross h fp ht0⟩

/-- Replaying a stale or equal `attestationVersion` (`version ≤ prev.attestationVersion`) is rejected. -/
theorem stale_version_attestation_rejected (st : BitsV31State)
    (actor : Nat) (tier : TrustTierV31) (version expiresAt hoursMilli h : Nat)
    (hstale : version ≤ (tierRecGetV31 st.tiers actor).attestationVersion) :
    applyBitsV31Step st (.attestTier actor tier version expiresAt hoursMilli) h = (.rejectedPolicy, st) := by
  unfold applyBitsV31Step; dsimp only
  rw [if_pos (Or.inr (Or.inl hstale))]

/-- **`B6` Zero Confiscation:** `.freezeAccount` (Freeze or Unfreeze) never modifies ANY account balance. -/
theorem freezeAccount_preserves_all_balances (st : BitsV31State)
    (actor : Nat) (freeze : Bool) (version h : Nat) :
    (applyBitsV31Step st (.freezeAccount actor freeze version) h).2.balances = st.balances := by
  unfold applyBitsV31Step; dsimp only
  split <;> rfl

/-- Frozen account cannot send P2P transfers; balance is 100% preserved. -/
theorem frozen_forbids_transfer_and_preserves_balance (st : BitsV31State)
    (sender recipient gross h : Nat) (fp : Bool)
    (hf : isFrozenV31 st.freezes sender = true) :
    let res := applyBitsV31Step st (.transfer sender recipient gross fp) h
    res = (.rejectedPolicy, st) ∧ balGet res.2.balances sender = balGet st.balances sender := by
  have heq : applyBitsV31Step st (.transfer sender recipient gross fp) h = (.rejectedPolicy, st) := by
    unfold applyBitsV31Step; dsimp only
    rw [if_pos (Or.inr (Or.inr hf))]
  exact ⟨heq, by rw [heq]⟩

/-- Frozen account cannot spend on primary shop purchases; balance is 100% preserved. -/
theorem frozen_forbids_purchase_and_preserves_balance (st : BitsV31State)
    (buyer developer amount h : Nat)
    (hf : isFrozenV31 st.freezes buyer = true) :
    let res := applyBitsV31Step st (.primaryPurchase buyer developer amount) h
    res = (.rejectedPolicy, st) ∧ balGet res.2.balances buyer = balGet st.balances buyer := by
  have heq : applyBitsV31Step st (.primaryPurchase buyer developer amount) h = (.rejectedPolicy, st) := by
    unfold applyBitsV31Step; dsimp only
    rw [if_pos (Or.inr hf)]
  exact ⟨heq, by rw [heq]⟩

/-- Frozen account cannot donate to supporter account; balance is 100% preserved. -/
theorem frozen_forbids_supporterDonate_and_preserves_balance (st : BitsV31State)
    (donor amount h : Nat)
    (hf : isFrozenV31 st.freezes donor = true) :
    let res := applyBitsV31Step st (.supporterDonate donor amount) h
    res = (.rejectedPolicy, st) ∧ balGet res.2.balances donor = balGet st.balances donor := by
  have heq : applyBitsV31Step st (.supporterDonate donor amount) h = (.rejectedPolicy, st) := by
    unfold applyBitsV31Step; dsimp only
    rw [if_pos (Or.inr hf)]
  exact ⟨heq, by rw [heq]⟩

/-- Frozen account cannot request a developer payout; balance is 100% preserved. -/
theorem frozen_forbids_redemption_request_and_preserves_balance (st : BitsV31State)
    (reqId requester amount h : Nat)
    (hf : isFrozenV31 st.freezes requester = true) :
    let res := applyBitsV31Step st (.requestRedemption reqId requester amount) h
    res = (.rejectedPolicy, st) ∧ balGet res.2.balances requester = balGet st.balances requester := by
  have heq : applyBitsV31Step st (.requestRedemption reqId requester amount) h = (.rejectedPolicy, st) := by
    unfold applyBitsV31Step; dsimp only
    rw [if_pos (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf)))))]
  exact ⟨heq, by rw [heq]⟩

/-- Frozen account's pending developer payout cannot settle; balances & escrow remain untouched. -/
theorem frozen_forbids_redemption_settlement_and_preserves_balance (st : BitsV31State)
    (reqId h : Nat) (entry : RedemptionEntryV31)
    (hfind : findRedemptionV31 st.redemptions reqId = some entry)
    (hf : isFrozenV31 st.freezes entry.requester = true) :
    let res := applyBitsV31Step st (.settleRedemption reqId) h
    res = (.rejectedPolicy, st) ∧ balGet res.2.balances entry.requester = balGet st.balances entry.requester := by
  have heq : applyBitsV31Step st (.settleRedemption reqId) h = (.rejectedPolicy, st) := by
    unfold applyBitsV31Step; dsimp only
    split
    · rfl
    · rw [hfind]; dsimp only
      rw [if_pos (Or.inr (Or.inl hf))]
  exact ⟨heq, by rw [heq]⟩

end BitblockProof
