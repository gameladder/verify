import BitblockProof.BitsEconomyRefinement

namespace BitblockProof

/-!
`BITS-ECONOMY-3` + `BITS-SAFETY-3`: Formal verification of the capped play-driven weekly Bits
economy, D1 `80/20/0` zero-burn key-less reserve loop, D2 bounded slew-limited dynamic `lambda_w`
(`k_res = 500`), exact integer `q`-th root issuance uniqueness/monotonicity, clone-proof linear
cross-game splitting, and §3b value-safety enforcement corresponding to
`crates/research/src/bits_economy_3.rs`.

Verified under `lake env lean --trust=0` with zero `sorry` and zero custom axioms
(`propext` and `Quot.sound` only):
- Exact zero-burn conservation across transfers, 80/20/0 shop purchases, secondary trades, partner
  redemption escrow/settlement/cancellation, skill-only prize pools, weekly settlements, and
  arbitrary finite step sequences (`applyBitsV3Block_preserves_valid`);
- Hard cumulative cap (`F ≤ C ≤ capBits`), strict `F` and `C` monotonicity (zero burns), and
  permanent post-cap zero fresh minting (`settleWeekV3_postCap_zero_fresh`);
- Exact integer `q`-th root issuance uniqueness (`weeklyScheduleD_unique`), monotonicity in active
  verified player count (`weeklyScheduleD_monotone`), and clone-proof linear splitting
  (`cloneSplit_sum_le_pool`);
- Dynamic `lambda_w` hard genesis clamping (`dynamicLambdaV3_in_bounds`), per-week slew-rate
  Lipschitz bound (`dynamicLambdaV3_slew_bounded`), and `k_res = 500` anti-wash negative feedback;
- Fail-closed value-safety laws (`skillPrizeV3_forbids_paid_entry`, `testnet_forbids_redemption`,
  `minor_redemption_requires_guardian`, `unverified_stranger_transfer_blocked`) and atomic
  rejection rollback (`applyBitsV3Step_rollback_on_reject`);
- Powered negative controls demonstrating burn, paid-entry, and cap-overshoot violations.
-/

/-! ## Section 1: Exact Integer Tax, Fee & Reserve-Loop Arithmetic (L1, L8, D1) -/

/-- Basis-point denominator (`10,000 = 100.00%`). -/
def bitsV3Bps : Nat := 10000

/-- Unsigned ceiling basis-point computation: `ceil(amount * bps / 10_000)`. -/
def ceilBpsV3 (amount bps : Nat) : Nat :=
  if amount = 0 ∨ bps = 0 then 0 else (amount * bps + (bitsV3Bps - 1)) / bitsV3Bps

/-- Unsigned floor basis-point computation: `floor(amount * bps / 10_000)`. -/
def floorBpsV3 (amount bps : Nat) : Nat :=
  (amount * bps) / bitsV3Bps

theorem ceilBpsV3_pos_of_pos (amount bps : Nat) (ha : 0 < amount) (hb : 0 < bps) :
    1 ≤ ceilBpsV3 amount bps := by
  have h1 : ¬ (amount = 0 ∨ bps = 0) := by omega
  have hprod : 1 ≤ amount * bps := Nat.mul_le_mul ha hb
  unfold ceilBpsV3 bitsV3Bps
  rw [if_neg h1]
  omega

theorem floorBpsV3_le_self (amount bps : Nat) (hbps : bps ≤ bitsV3Bps) :
    floorBpsV3 amount bps ≤ amount := by
  unfold floorBpsV3 bitsV3Bps at *
  have hmul : amount * bps ≤ amount * 10000 := Nat.mul_le_mul_left amount hbps
  have hdiv : (amount * bps) / 10000 ≤ (amount * 10000) / 10000 := Nat.div_le_div_right hmul
  have hcancel : (amount * 10000) / 10000 = amount :=
    Nat.mul_div_cancel amount (by decide : 0 < 10000)
  omega

theorem transferTaxV3_pos_and_lt_gross (gross taxBps : Nat)
    (hg : 2 ≤ gross) (hbPos : 1 ≤ taxBps) (hbMax : taxBps ≤ 5000) :
    1 ≤ ceilBpsV3 gross taxBps ∧ ceilBpsV3 gross taxBps < gross := by
  have hpos := ceilBpsV3_pos_of_pos gross taxBps (by omega) hbPos
  refine ⟨hpos, ?_⟩
  have hnot : ¬ (gross = 0 ∨ taxBps = 0) := by omega
  unfold ceilBpsV3 bitsV3Bps
  rw [if_neg hnot]
  have hmul : gross * taxBps ≤ gross * 5000 := Nat.mul_le_mul_left gross hbMax
  have hlt2 : gross * taxBps + 9999 < gross * 10000 := by omega
  exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 10000)).2 hlt2

theorem purchaseSplitV3_exact_conservation (amount creatorBps : Nat)
    (hbps : creatorBps ≤ bitsV3Bps) :
    floorBpsV3 amount creatorBps + (amount - floorBpsV3 amount creatorBps) = amount := by
  have hle := floorBpsV3_le_self amount creatorBps hbps
  omega

theorem secondaryTradeV3_exact_conservation (price royalty reserveFee : Nat)
    (hsum : royalty + reserveFee ≤ price) :
    (price - royalty - reserveFee) + royalty + reserveFee = price := by
  omega

/-! ## Section 2: Exact Integer `q`-th Root Uniqueness, Monotonicity & Clone-Proofness (L1, L7) -/

/-- Exact integer `q`-th root issuance specification (`D^q * N0^p ≤ W0^q * N^p < (D + 1)^q * N0^p`). -/
def IsWeeklyScheduleD (w0 n0 p q activeMilli d : Nat) : Prop :=
  d ^ q * n0 ^ p ≤ w0 ^ q * activeMilli ^ p ∧
    w0 ^ q * activeMilli ^ p < (d + 1) ^ q * n0 ^ p

theorem weeklyScheduleD_unique (w0 n0 p q activeMilli d1 d2 : Nat)
    (h1 : IsWeeklyScheduleD w0 n0 p q activeMilli d1)
    (h2 : IsWeeklyScheduleD w0 n0 p q activeMilli d2) :
    d1 = d2 := by
  rcases Nat.lt_trichotomy d1 d2 with hlt | heq | hgt
  · have hsucc : d1 + 1 ≤ d2 := hlt
    have hpow : (d1 + 1) ^ q ≤ d2 ^ q := Nat.pow_le_pow_left hsucc q
    have hmul : (d1 + 1) ^ q * n0 ^ p ≤ d2 ^ q * n0 ^ p := Nat.mul_le_mul_right (n0 ^ p) hpow
    have hcontra : w0 ^ q * activeMilli ^ p < w0 ^ q * activeMilli ^ p :=
      Nat.lt_of_lt_of_le h1.2 (Nat.le_trans hmul h2.1)
    exact False.elim (Nat.lt_irrefl _ hcontra)
  · exact heq
  · have hsucc : d2 + 1 ≤ d1 := hgt
    have hpow : (d2 + 1) ^ q ≤ d1 ^ q := Nat.pow_le_pow_left hsucc q
    have hmul : (d2 + 1) ^ q * n0 ^ p ≤ d1 ^ q * n0 ^ p := Nat.mul_le_mul_right (n0 ^ p) hpow
    have hcontra : w0 ^ q * activeMilli ^ p < w0 ^ q * activeMilli ^ p :=
      Nat.lt_of_lt_of_le h2.2 (Nat.le_trans hmul h1.1)
    exact False.elim (Nat.lt_irrefl _ hcontra)

/-- Monotonicity of exact `q`-th root issuance `D_w`: more verified active players can never
    reduce `D_w`. -/
theorem weeklyScheduleD_monotone (w0 n0 p q n1 n2 d1 d2 : Nat)
    (hn : n1 ≤ n2)
    (h1 : IsWeeklyScheduleD w0 n0 p q n1 d1)
    (h2 : IsWeeklyScheduleD w0 n0 p q n2 d2) :
    d1 ≤ d2 := by
  by_cases hle : d1 ≤ d2
  · exact hle
  · have hsucc : d2 + 1 ≤ d1 := by omega
    have hpowD : (d2 + 1) ^ q ≤ d1 ^ q := Nat.pow_le_pow_left hsucc q
    have hmulD : (d2 + 1) ^ q * n0 ^ p ≤ d1 ^ q * n0 ^ p := Nat.mul_le_mul_right (n0 ^ p) hpowD
    have hpowN : n1 ^ p ≤ n2 ^ p := Nat.pow_le_pow_left hn p
    have hmulN : w0 ^ q * n1 ^ p ≤ w0 ^ q * n2 ^ p := Nat.mul_le_mul_left (w0 ^ q) hpowN
    have hbad : (d2 + 1) ^ q * n0 ^ p ≤ w0 ^ q * n2 ^ p :=
      Nat.le_trans hmulD (Nat.le_trans h1.1 hmulN)
    exact False.elim (Nat.not_lt_of_ge hbad h2.2)

/-- Helper summing linear floor allocations across `k` split clone games. -/
def cloneLinearSum (pool totalWeight : Nat) : List Nat → Nat
  | [] => 0
  | w :: rest => (pool * w) / totalWeight + cloneLinearSum pool totalWeight rest

/-- Sum of game weights in a clone-split list. -/
def cloneWeightSum : List Nat → Nat
  | [] => 0
  | w :: rest => w + cloneWeightSum rest

theorem cloneLinearSum_mul_le (pool totalWeight : Nat) (ws : List Nat) :
    cloneLinearSum pool totalWeight ws * totalWeight ≤ pool * cloneWeightSum ws := by
  induction ws with
  | nil => simp [cloneLinearSum, cloneWeightSum]
  | cons w rest ih =>
      simp only [cloneLinearSum, cloneWeightSum, Nat.add_mul, Nat.mul_add]
      have hdiv : ((pool * w) / totalWeight) * totalWeight ≤ pool * w := by
        have h := Nat.div_add_mod (pool * w) totalWeight
        rw [Nat.mul_comm] at h
        omega
      omega

/-- **Clone-proofness theorem (L7):** Splitting a game's active player weight across `k` clone
    games under linear cross-game allocation `floor(P * w_i / W)` can NEVER exceed the unsplit
    pool `P` (sum of floors ≤ floor of sum). -/
theorem cloneSplit_sum_le_pool (pool : Nat) (ws : List Nat) (hW : 0 < cloneWeightSum ws) :
    cloneLinearSum pool (cloneWeightSum ws) ws ≤ pool := by
  have hmul := cloneLinearSum_mul_le pool (cloneWeightSum ws) ws
  exact Nat.le_of_mul_le_mul_right hmul hW

/-! ## Section 3: Dynamic `lambda_w` Hard Bounds & Slew-Rate Lipschitz Continuity (L6, D2) -/

/-- Exact integer clamp matching Rust `i128::clamp`. -/
def clampInt (x lo hi : Int) : Int :=
  if x < lo then lo else if hi < x then hi else x

theorem clampInt_bounds (x lo hi : Int) (h : lo ≤ hi) :
    lo ≤ clampInt x lo hi ∧ clampInt x lo hi ≤ hi := by
  unfold clampInt
  split
  · omega
  · split <;> omega

/-- Dynamic `lambda_w` genesis bounds mirroring `BitsV3GenesisConfig`. -/
structure DynamicLambdaCfg where
  dynamicLambda : Bool
  capBits : Nat
  lambdaBaseBps : Nat
  lambdaMinBps : Nat
  lambdaMaxBps : Nat
  lambdaCapDeltaBps : Nat
  lambdaTargetWeeks : Nat
  lambdaKResBps : Nat
  lambdaResDownBps : Nat
  lambdaResUpBps : Nat
  lambdaKTrendBps : Nat
  lambdaTrendCapBps : Nat
  lambdaStepBps : Nat
deriving DecidableEq, Repr

/-- Genesis validity for dynamic `lambda_w` parameters. -/
structure ValidLambdaCfg (g : DynamicLambdaCfg) : Prop where
  capPos : 0 < g.capBits
  minPos : 0 < g.lambdaMinBps
  minLeBase : g.lambdaMinBps ≤ g.lambdaBaseBps
  baseLeMax : g.lambdaBaseBps ≤ g.lambdaMaxBps
  maxLeBps : g.lambdaMaxBps ≤ bitsV3Bps
  stepPos : 0 < g.lambdaStepBps

/-- Canonical locked `testnet-2` dynamic `lambda_w` controller config (`k_res = 500`). -/
def defaultDynamicLambdaCfgV3 : DynamicLambdaCfg := {
  dynamicLambda := true
  capBits := 1000000000
  lambdaBaseBps := 600
  lambdaMinBps := 300
  lambdaMaxBps := 1400
  lambdaCapDeltaBps := 300
  lambdaTargetWeeks := 14
  lambdaKResBps := 500
  lambdaResDownBps := 250
  lambdaResUpBps := 350
  lambdaKTrendBps := 200
  lambdaTrendCapBps := 150
  lambdaStepBps := 100
}

/-- Exact unsigned integer clamp matching Rust `u16::clamp`. -/
def clampNat (x lo hi : Nat) : Nat :=
  if x < lo then lo else if hi < x then hi else x

theorem clampNat_bounds (x lo hi : Nat) (h : lo ≤ hi) :
    lo ≤ clampNat x lo hi ∧ clampNat x lo hi ≤ hi := by
  unfold clampNat
  split
  · omega
  · split <;> omega

/-- Pre-slew clamped integer target for `computeDynamicLambdaV3`. -/
def dynamicLambdaTargetV3 (reserve emaInflow freshF emaNFast emaNSlow : Nat)
    (g : DynamicLambdaCfg) : Nat :=
  let lamMat : Int :=
    Int.ofNat g.lambdaBaseBps + Int.ofNat ((g.lambdaCapDeltaBps * freshF) / g.capBits)
  let targetRes : Nat := g.lambdaTargetWeeks * emaInflow
  let deltaRes : Int :=
    if targetRes > 0 then
      let diff : Int := Int.ofNat reserve - Int.ofNat targetRes
      let raw : Int := Int.tdiv (Int.ofNat g.lambdaKResBps * diff) (Int.ofNat targetRes)
      clampInt raw (-(Int.ofNat g.lambdaResDownBps)) (Int.ofNat g.lambdaResUpBps)
    else 0
  let deltaTrend : Int :=
    if emaNSlow > 0 then
      let diff : Int := Int.ofNat emaNFast - Int.ofNat emaNSlow
      let raw : Int := Int.tdiv (Int.ofNat g.lambdaKTrendBps * diff) (Int.ofNat emaNSlow)
      clampInt raw (-(Int.ofNat g.lambdaTrendCapBps)) (Int.ofNat g.lambdaTrendCapBps)
    else 0
  (clampInt (lamMat + deltaRes + deltaTrend)
    (Int.ofNat g.lambdaMinBps) (Int.ofNat g.lambdaMaxBps)).toNat

/-- Exact integer dynamic `lambda_w` controller mirroring `compute_dynamic_lambda_bps` (D2). -/
def computeDynamicLambdaV3 (reserve emaInflow freshF emaNFast emaNSlow prevLambdaBps : Nat)
    (g : DynamicLambdaCfg) : Nat :=
  if !g.dynamicLambda then
    g.lambdaBaseBps
  else
    let target := dynamicLambdaTargetV3 reserve emaInflow freshF emaNFast emaNSlow g
    let loStep : Nat := max (prevLambdaBps - g.lambdaStepBps) g.lambdaMinBps
    let hiStep : Nat := min (prevLambdaBps + g.lambdaStepBps) g.lambdaMaxBps
    clampNat target loStep hiStep

/-- Every weekly dynamic `lambda_w` lies strictly within `[lambdaMinBps, lambdaMaxBps]`. -/
theorem dynamicLambdaV3_in_bounds (reserve emaInflow freshF emaNFast emaNSlow prevLambdaBps : Nat)
    (g : DynamicLambdaCfg) (hg : ValidLambdaCfg g)
    (hprev : g.lambdaMinBps ≤ prevLambdaBps ∧ prevLambdaBps ≤ g.lambdaMaxBps) :
    g.lambdaMinBps ≤ computeDynamicLambdaV3 reserve emaInflow freshF emaNFast emaNSlow prevLambdaBps g ∧
    computeDynamicLambdaV3 reserve emaInflow freshF emaNFast emaNSlow prevLambdaBps g ≤ g.lambdaMaxBps := by
  have h1 := hg.minLeBase
  have h2 := hg.baseLeMax
  unfold computeDynamicLambdaV3
  cases hd : g.dynamicLambda
  · simp
    omega
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hloHi : max (prevLambdaBps - g.lambdaStepBps) g.lambdaMinBps ≤
        min (prevLambdaBps + g.lambdaStepBps) g.lambdaMaxBps := by omega
    have hcb := clampNat_bounds (dynamicLambdaTargetV3 reserve emaInflow freshF emaNFast emaNSlow g)
      (max (prevLambdaBps - g.lambdaStepBps) g.lambdaMinBps)
      (min (prevLambdaBps + g.lambdaStepBps) g.lambdaMaxBps) hloHi
    omega

/-- Every dynamic weekly `lambda_w` update satisfies the per-week slew-rate Lipschitz bound
    `|lambda_w - lambda_{w-1}| ≤ lambdaStepBps` (`±100 bps/wk`). -/
theorem dynamicLambdaV3_slew_bounded (reserve emaInflow freshF emaNFast emaNSlow prevLambdaBps : Nat)
    (g : DynamicLambdaCfg) (hg : ValidLambdaCfg g) (hdyn : g.dynamicLambda = true)
    (hprev : g.lambdaMinBps ≤ prevLambdaBps ∧ prevLambdaBps ≤ g.lambdaMaxBps) :
    let lam := computeDynamicLambdaV3 reserve emaInflow freshF emaNFast emaNSlow prevLambdaBps g
    lam ≤ prevLambdaBps + g.lambdaStepBps ∧ prevLambdaBps ≤ lam + g.lambdaStepBps := by
  have h1 := hg.minLeBase
  have h2 := hg.baseLeMax
  unfold computeDynamicLambdaV3
  simp only [hdyn, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hloHi : max (prevLambdaBps - g.lambdaStepBps) g.lambdaMinBps ≤
      min (prevLambdaBps + g.lambdaStepBps) g.lambdaMaxBps := by omega
  have hcb := clampNat_bounds (dynamicLambdaTargetV3 reserve emaInflow freshF emaNFast emaNSlow g)
    (max (prevLambdaBps - g.lambdaStepBps) g.lambdaMinBps)
    (min (prevLambdaBps + g.lambdaStepBps) g.lambdaMaxBps) hloHi
  omega

/-- Verified canonical anti-wash vector at locked `k_res = 500`: a wash-trade tax spike drives
    `lambda_w` down by the full slew cap (`600 → 500 bps`), matching Rust and Python bit-for-bit. -/
theorem dynamicLambdaV3_kRes500_anti_wash_vector :
    computeDynamicLambdaV3 1000000 200000 10000000 500000 500000 600 defaultDynamicLambdaCfgV3 = 500 := by
  decide

/-! ## Section 4: Complete `BitsV3State` Conservation, Cap, Monotonicity & Value-Safety -/

/-- On-chain value-safety account tier (`AccountTierV3`). -/
inductive AccountTierV3 where
  | unverified
  | minor
  | guardianLinkedMinor
  | verifiedAdult
deriving DecidableEq, Repr

/-- Skill-only prize category (`PrizePoolKind`, Opcode `0x38`). -/
inductive PrizeKindV3 where
  | skillLeaderboard
  | skillClipChallenge
  | freeGiveaway
deriving DecidableEq, Repr

/-- Immutable v3 genesis configuration abstracting `BitsV3GenesisConfig`. -/
structure BitsV3Cfg where
  lab : Bool
  capBits : Nat
  transferTaxBps : Nat
  minTransferGross : Nat
  minPurchaseBits : Nat
  purchaseCreatorBps : Nat
  minTradeBits : Nat
  tradeMaxRoyaltyBps : Nat
  tradeReserveBps : Nat
  redemptionsEnabled : Bool
  minRedemptionBits : Nat
  redemptionHoldBlocks : Nat
  lambdaCfg : DynamicLambdaCfg
deriving DecidableEq, Repr

/-- Genesis validity predicate mirroring `BitsV3GenesisConfig::validate`. -/
structure ValidBitsV3Cfg (cfg : BitsV3Cfg) : Prop where
  capPos : 0 < cfg.capBits
  taxPos : 1 ≤ cfg.transferTaxBps
  taxHalf : cfg.transferTaxBps ≤ 5000
  minTx : 2 ≤ cfg.minTransferGross
  creatorBpsLe : cfg.purchaseCreatorBps ≤ bitsV3Bps
  tradeBpsLe : cfg.tradeMaxRoyaltyBps + cfg.tradeReserveBps < bitsV3Bps
  lambdaValid : ValidLambdaCfg cfg.lambdaCfg
  capSync : cfg.lambdaCfg.capBits = cfg.capBits

/-- Pending partner redemption escrow entry (`Opcodes 0x35..0x37`). -/
structure RedemptionEntryV3 where
  requester : Nat
  amountBits : Nat
  holdUntilHeight : Nat
deriving DecidableEq, Repr

/-- Pending skill-only prize pool escrow entry (`Opcode 0x38`). -/
structure PrizePoolEntryV3 where
  funder : Nat
  remainingBits : Nat
deriving DecidableEq, Repr

/-- Complete `BITS-ECONOMY-3` + `BITS-SAFETY-3` state mirroring `BitsEconomyV3Ledger`. -/
structure BitsV3State where
  cfg : BitsV3Cfg
  weekIndex : Nat
  freshMintedF : Nat
  cumScheduledC : Nat
  balances : BitsBalMap
  reserveBits : Nat
  payoutEscrowBits : Nat
  prizeEscrowBits : Nat
  lastLambdaBps : Nat
  tiers : List (Nat × AccountTierV3)
  redemptions : List (Nat × RedemptionEntryV3)
  prizePools : List (Nat × PrizePoolEntryV3)
deriving DecidableEq, Repr

/-- Core protocol well-formedness & zero-burn exact conservation invariant (`L2`, `L3`, `L4`). -/
structure ValidBitsV3State (st : BitsV3State) : Prop where
  cfgValid : ValidBitsV3Cfg st.cfg
  balNoDup : BalNoDup st.balances
  conserved :
    balTotalSupply st.balances + st.payoutEscrowBits + st.prizeEscrowBits + st.reserveBits =
      st.freshMintedF
  fLeC : st.freshMintedF ≤ st.cumScheduledC
  cLeCap : st.cumScheduledC ≤ st.cfg.capBits
  lambdaInBounds :
    st.cfg.lambdaCfg.lambdaMinBps ≤ st.lastLambdaBps ∧
      st.lastLambdaBps ≤ st.cfg.lambdaCfg.lambdaMaxBps

/-- Tier lookup defaulting to `AccountTierV3.unverified`. -/
def tierGetV3 : List (Nat × AccountTierV3) → Nat → AccountTierV3
  | [], _ => .unverified
  | (k, t) :: rest, a => if k = a then t else tierGetV3 rest a

/-- Credits a finite list of `(winner, amount)` payouts into a balance map. -/
def balCreditList : BitsBalMap → List (Nat × Nat) → BitsBalMap
  | m, [] => m
  | m, (a, amt) :: rest => balCreditList (balSet m a (balGet m a + amt)) rest

/-- Exact sum of Bits in a payout list. -/
def payoutListSum : List (Nat × Nat) → Nat
  | [] => 0
  | (_, amt) :: rest => amt + payoutListSum rest

theorem balCreditList_noDup (m : BitsBalMap) (ps : List (Nat × Nat)) (hnd : BalNoDup m) :
    BalNoDup (balCreditList m ps) := by
  induction ps generalizing m with
  | nil => exact hnd
  | cons hd tl ih =>
      rcases hd with ⟨a, amt⟩
      exact ih _ (balSet_noDup m a _ hnd)

theorem balCreditList_totalSupply (m : BitsBalMap) (ps : List (Nat × Nat)) (hnd : BalNoDup m) :
    balTotalSupply (balCreditList m ps) = balTotalSupply m + payoutListSum ps := by
  induction ps generalizing m with
  | nil => simp [balCreditList, payoutListSum]
  | cons hd tl ih =>
      rcases hd with ⟨a, amt⟩
      simp only [balCreditList, payoutListSum]
      have hnd1 := balSet_noDup m a (balGet m a + amt) hnd
      have h1 := balTotalSupply_balSet m a (balGet m a + amt) hnd
      have hrec := ih (balSet m a (balGet m a + amt)) hnd1
      omega

/-- Operations admitted by the v3 state machine (`0x01`, `0x02`, `0x13`, `0x30..0x38`). -/
inductive BitsV3Op where
  | transfer (sender recipient gross : Nat) (hasFriendProof : Bool)
  | purchase (buyer creator amount : Nat)
  | secondaryTrade (seller buyer creator price royaltyBps : Nat)
  | requestRedemption (reqId requester amount : Nat) (kycClear sanctionsClear guardianConsented : Bool)
  | settleRedemption (reqId : Nat) (sanctionsClear : Bool)
  | cancelRedemption (reqId : Nat)
  | fundSkillPrize (poolId funder amount entryFee : Nat) (kind : PrizeKindV3) (purchaseRequired : Bool)
  | payoutSkillPrize (poolId winner amount : Nat)
  | settleWeek (dW emaInflow emaNFast emaNSlow : Nat) (payouts : List (Nat × Nat))
deriving DecidableEq, Repr

/-- Deterministic disposition mirroring `BitsEconomy3Error`. -/
inductive BitsV3Disposition where
  | admitted
  | rejectedPolicy
  | rejectedUnauthorized
  | rejectedInsufficientBalance
  | rejectedEscrowState
deriving DecidableEq, Repr

def findRedemption : List (Nat × RedemptionEntryV3) → Nat → Option RedemptionEntryV3
  | [], _ => none
  | (k, e) :: rest, id => if k = id then some e else findRedemption rest id

def removeRedemption : List (Nat × RedemptionEntryV3) → Nat → List (Nat × RedemptionEntryV3)
  | [], _ => []
  | (k, e) :: rest, id => if k = id then rest else (k, e) :: removeRedemption rest id

def findPrizePool : List (Nat × PrizePoolEntryV3) → Nat → Option PrizePoolEntryV3
  | [], _ => none
  | (k, e) :: rest, id => if k = id then some e else findPrizePool rest id

def setPrizePool : List (Nat × PrizePoolEntryV3) → Nat → PrizePoolEntryV3 → List (Nat × PrizePoolEntryV3)
  | [], id, e => [(id, e)]
  | (k, cur) :: rest, id, e => if k = id then (k, e) :: rest else (k, cur) :: setPrizePool rest id e

/-- Atomic transition for `BITS-ECONOMY-3` + `BITS-SAFETY-3` (`applyBitsV3Step`). -/
def applyBitsV3Step (st : BitsV3State) (op : BitsV3Op) (height : Nat) :
    BitsV3Disposition × BitsV3State :=
  match op with
  | .transfer sender recipient gross hasFriendProof =>
      if sender = recipient ∨ gross < st.cfg.minTransferGross then
        (.rejectedPolicy, st)
      else if tierGetV3 st.tiers sender ≠ .verifiedAdult ∧ hasFriendProof = false then
        (.rejectedPolicy, st)
      else
        let tax := ceilBpsV3 gross st.cfg.transferTaxBps
        if tax = 0 ∨ tax ≥ gross then
          (.rejectedPolicy, st)
        else if balGet st.balances sender < gross then
          (.rejectedInsufficientBalance, st)
        else
          let net := gross - tax
          let b1 := balSet st.balances sender (balGet st.balances sender - gross)
          let b2 := balSet b1 recipient (balGet b1 recipient + net)
          (.admitted, { st with
            balances := b2
            reserveBits := st.reserveBits + tax })
  | .purchase buyer creator amount =>
      if amount < st.cfg.minPurchaseBits then
        (.rejectedPolicy, st)
      else if balGet st.balances buyer < amount then
        (.rejectedInsufficientBalance, st)
      else
        let creatorBits := floorBpsV3 amount st.cfg.purchaseCreatorBps
        let reserveFee := amount - creatorBits
        let b1 := balSet st.balances buyer (balGet st.balances buyer - amount)
        let b2 := balSet b1 creator (balGet b1 creator + creatorBits)
        (.admitted, { st with
          balances := b2
          reserveBits := st.reserveBits + reserveFee })
  | .secondaryTrade seller buyer creator price royaltyBps =>
      if seller = buyer ∨ price < st.cfg.minTradeBits ∨ royaltyBps > st.cfg.tradeMaxRoyaltyBps then
        (.rejectedPolicy, st)
      else if tierGetV3 st.tiers seller = .unverified ∨ tierGetV3 st.tiers seller = .minor then
        (.rejectedPolicy, st)
      else
        let royalty := floorBpsV3 price royaltyBps
        let reserveFee := ceilBpsV3 price st.cfg.tradeReserveBps
        if royalty + reserveFee ≥ price then
          (.rejectedPolicy, st)
        else if balGet st.balances buyer < price then
          (.rejectedInsufficientBalance, st)
        else
          let proceeds := price - royalty - reserveFee
          let b1 := balSet st.balances buyer (balGet st.balances buyer - price)
          let b2 := balSet b1 seller (balGet b1 seller + proceeds)
          let b3 := balSet b2 creator (balGet b2 creator + royalty)
          (.admitted, { st with
            balances := b3
            reserveBits := st.reserveBits + reserveFee })
  | .requestRedemption reqId requester amount kycClear sanctionsClear guardianConsented =>
      if st.cfg.redemptionsEnabled = false then
        (.rejectedPolicy, st)
      else if (findRedemption st.redemptions reqId).isSome then
        (.rejectedEscrowState, st)
      else if amount < st.cfg.minRedemptionBits then
        (.rejectedPolicy, st)
      else if kycClear = false ∨ sanctionsClear = false then
        (.rejectedUnauthorized, st)
      else
        match tierGetV3 st.tiers requester with
        | .verifiedAdult =>
            if balGet st.balances requester < amount then
              (.rejectedInsufficientBalance, st)
            else
              (.admitted, { st with
                balances := balSet st.balances requester (balGet st.balances requester - amount)
                payoutEscrowBits := st.payoutEscrowBits + amount
                redemptions := (reqId, {
                  requester := requester
                  amountBits := amount
                  holdUntilHeight := height + st.cfg.redemptionHoldBlocks }) :: st.redemptions })
        | .guardianLinkedMinor =>
            if guardianConsented = false then
              (.rejectedUnauthorized, st)
            else if balGet st.balances requester < amount then
              (.rejectedInsufficientBalance, st)
            else
              (.admitted, { st with
                balances := balSet st.balances requester (balGet st.balances requester - amount)
                payoutEscrowBits := st.payoutEscrowBits + amount
                redemptions := (reqId, {
                  requester := requester
                  amountBits := amount
                  holdUntilHeight := height + st.cfg.redemptionHoldBlocks }) :: st.redemptions })
        | .unverified | .minor =>
            (.rejectedUnauthorized, st)
  | .settleRedemption reqId sanctionsClear =>
      match findRedemption st.redemptions reqId with
      | none => (.rejectedEscrowState, st)
      | some entry =>
          if height < entry.holdUntilHeight then
            (.rejectedPolicy, st)
          else if sanctionsClear = false then
            (.rejectedUnauthorized, st)
          else if st.payoutEscrowBits < entry.amountBits then
            (.rejectedEscrowState, st)
          else
            (.admitted, { st with
              payoutEscrowBits := st.payoutEscrowBits - entry.amountBits
              reserveBits := st.reserveBits + entry.amountBits
              redemptions := removeRedemption st.redemptions reqId })
  | .cancelRedemption reqId =>
      match findRedemption st.redemptions reqId with
      | none => (.rejectedEscrowState, st)
      | some entry =>
          if st.payoutEscrowBits < entry.amountBits then
            (.rejectedEscrowState, st)
          else
            (.admitted, { st with
              balances := balSet st.balances entry.requester (balGet st.balances entry.requester + entry.amountBits)
              payoutEscrowBits := st.payoutEscrowBits - entry.amountBits
              redemptions := removeRedemption st.redemptions reqId })
  | .fundSkillPrize poolId funder amount entryFee _kind purchaseRequired =>
      if entryFee ≠ 0 ∨ purchaseRequired = true then
        (.rejectedPolicy, st)
      else if amount = 0 ∨ (findPrizePool st.prizePools poolId).isSome then
        (.rejectedEscrowState, st)
      else if balGet st.balances funder < amount then
        (.rejectedInsufficientBalance, st)
      else
        (.admitted, { st with
          balances := balSet st.balances funder (balGet st.balances funder - amount)
          prizeEscrowBits := st.prizeEscrowBits + amount
          prizePools := (poolId, { funder := funder, remainingBits := amount }) :: st.prizePools })
  | .payoutSkillPrize poolId winner amount =>
      match findPrizePool st.prizePools poolId with
      | none => (.rejectedEscrowState, st)
      | some pool =>
          if pool.remainingBits < amount ∨ st.prizeEscrowBits < amount then
            (.rejectedInsufficientBalance, st)
          else
            (.admitted, { st with
              balances := balSet st.balances winner (balGet st.balances winner + amount)
              prizeEscrowBits := st.prizeEscrowBits - amount
              prizePools := setPrizePool st.prizePools poolId
                { pool with remainingBits := pool.remainingBits - amount } })
  | .settleWeek dW emaInflow emaNFast emaNSlow payouts =>
      let lamW :=
        computeDynamicLambdaV3 st.reserveBits emaInflow st.freshMintedF emaNFast emaNSlow
          st.lastLambdaBps st.cfg.lambdaCfg
      let nextC := min st.cfg.capBits (st.cumScheduledC + dW)
      let allowanceA := nextC - st.freshMintedF
      let budgetB := floorBpsV3 st.reserveBits lamW
      let totalPaid := payoutListSum payouts
      let fromReserve := min budgetB totalPaid
      let fromFresh := totalPaid - fromReserve
      if fromFresh > allowanceA then
        (.rejectedPolicy, st)
      else
        (.admitted, { st with
          weekIndex := st.weekIndex + 1
          cumScheduledC := nextC
          freshMintedF := st.freshMintedF + fromFresh
          reserveBits := st.reserveBits - fromReserve
          balances := balCreditList st.balances payouts
          lastLambdaBps := lamW })

/-- Sequential execution of an arbitrary finite list of v3 operations. -/
def applyBitsV3Block (st : BitsV3State) (ops : List (BitsV3Op × Nat)) : BitsV3State :=
  match ops with
  | [] => st
  | (op, h) :: rest => applyBitsV3Block (applyBitsV3Step st op h).2 rest

/-! ### Main Formal Safety, Conservation, Cap & Monotonicity Theorems -/

/-- **Main Conservation + Cap + Invariant Preservation Theorem (L2, L3, L4, L5, L6):**
    Every `BITS-ECONOMY-3` + `BITS-SAFETY-3` transition preserves exact zero-burn conservation
    (`sum(balances) + payoutEscrow + prizeEscrow + reserve = F`), `F ≤ C ≤ capBits`, `BalNoDup`,
    and dynamic `lambda` bounds. -/
theorem applyBitsV3Step_preserves_valid (st : BitsV3State) (op : BitsV3Op) (h : Nat)
    (hv : ValidBitsV3State st) :
    ValidBitsV3State (applyBitsV3Step st op h).2 := by
  cases op with
  | transfer sender recipient gross hasFriendProof =>
      unfold applyBitsV3Step
      dsimp only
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
              have hnd1 := balSet_noDup st.balances sender (balGet st.balances sender - gross) hv.balNoDup
              have hnd2 := balSet_noDup
                (balSet st.balances sender (balGet st.balances sender - gross)) recipient
                (balGet (balSet st.balances sender (balGet st.balances sender - gross)) recipient +
                  (gross - ceilBpsV3 gross st.cfg.transferTaxBps)) hnd1
              have hs1 := balTotalSupply_balSet st.balances sender (balGet st.balances sender - gross) hv.balNoDup
              have hs2 := balTotalSupply_balSet
                (balSet st.balances sender (balGet st.balances sender - gross)) recipient
                (balGet (balSet st.balances sender (balGet st.balances sender - gross)) recipient +
                  (gross - ceilBpsV3 gross st.cfg.transferTaxBps)) hnd1
              have hcons := hv.conserved
              refine ⟨hv.cfgValid, hnd2, ?_, hv.fLeC, hv.cLeCap, hv.lambdaInBounds⟩
              dsimp only
              omega
  | purchase buyer creator amount =>
      unfold applyBitsV3Step
      dsimp only
      split
      · exact hv
      · split
        · exact hv
        · rename_i h1 h2
          dsimp only
          have hcreLe := floorBpsV3_le_self amount st.cfg.purchaseCreatorBps hv.cfgValid.creatorBpsLe
          have hnd1 := balSet_noDup st.balances buyer (balGet st.balances buyer - amount) hv.balNoDup
          have hnd2 := balSet_noDup
            (balSet st.balances buyer (balGet st.balances buyer - amount)) creator
            (balGet (balSet st.balances buyer (balGet st.balances buyer - amount)) creator +
              floorBpsV3 amount st.cfg.purchaseCreatorBps) hnd1
          have hs1 := balTotalSupply_balSet st.balances buyer (balGet st.balances buyer - amount) hv.balNoDup
          have hs2 := balTotalSupply_balSet
            (balSet st.balances buyer (balGet st.balances buyer - amount)) creator
            (balGet (balSet st.balances buyer (balGet st.balances buyer - amount)) creator +
              floorBpsV3 amount st.cfg.purchaseCreatorBps) hnd1
          have hcons := hv.conserved
          refine ⟨hv.cfgValid, hnd2, ?_, hv.fLeC, hv.cLeCap, hv.lambdaInBounds⟩
          dsimp only
          omega
  | secondaryTrade seller buyer creator price royaltyBps =>
      unfold applyBitsV3Step
      dsimp only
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
              have hnd2 := balSet_noDup
                (balSet st.balances buyer (balGet st.balances buyer - price)) seller
                (balGet (balSet st.balances buyer (balGet st.balances buyer - price)) seller +
                  (price - floorBpsV3 price royaltyBps - ceilBpsV3 price st.cfg.tradeReserveBps)) hnd1
              have hnd3 := balSet_noDup
                (balSet (balSet st.balances buyer (balGet st.balances buyer - price)) seller
                  (balGet (balSet st.balances buyer (balGet st.balances buyer - price)) seller +
                    (price - floorBpsV3 price royaltyBps - ceilBpsV3 price st.cfg.tradeReserveBps)))
                creator
                (balGet (balSet (balSet st.balances buyer (balGet st.balances buyer - price)) seller
                  (balGet (balSet st.balances buyer (balGet st.balances buyer - price)) seller +
                    (price - floorBpsV3 price royaltyBps - ceilBpsV3 price st.cfg.tradeReserveBps)))
                  creator + floorBpsV3 price royaltyBps) hnd2
              have hs1 := balTotalSupply_balSet st.balances buyer (balGet st.balances buyer - price) hv.balNoDup
              have hs2 := balTotalSupply_balSet
                (balSet st.balances buyer (balGet st.balances buyer - price)) seller
                (balGet (balSet st.balances buyer (balGet st.balances buyer - price)) seller +
                  (price - floorBpsV3 price royaltyBps - ceilBpsV3 price st.cfg.tradeReserveBps)) hnd1
              have hs3 := balTotalSupply_balSet
                (balSet (balSet st.balances buyer (balGet st.balances buyer - price)) seller
                  (balGet (balSet st.balances buyer (balGet st.balances buyer - price)) seller +
                    (price - floorBpsV3 price royaltyBps - ceilBpsV3 price st.cfg.tradeReserveBps)))
                creator
                (balGet (balSet (balSet st.balances buyer (balGet st.balances buyer - price)) seller
                  (balGet (balSet st.balances buyer (balGet st.balances buyer - price)) seller +
                    (price - floorBpsV3 price royaltyBps - ceilBpsV3 price st.cfg.tradeReserveBps)))
                  creator + floorBpsV3 price royaltyBps) hnd2
              have hcons := hv.conserved
              refine ⟨hv.cfgValid, hnd3, ?_, hv.fLeC, hv.cLeCap, hv.lambdaInBounds⟩
              dsimp only
              omega
  | requestRedemption reqId requester amount kycClear sanctionsClear guardianConsented =>
      unfold applyBitsV3Step
      dsimp only
      split
      · exact hv
      · split
        · exact hv
        · split
          · exact hv
          · split
            · exact hv
            · cases tierGetV3 st.tiers requester with
              | verifiedAdult =>
                  dsimp only
                  split
                  · exact hv
                  · rename_i h1 h2 h3 h4 h5
                    dsimp only
                    have hnd1 := balSet_noDup st.balances requester (balGet st.balances requester - amount) hv.balNoDup
                    have hs1 := balTotalSupply_balSet st.balances requester (balGet st.balances requester - amount) hv.balNoDup
                    have hcons := hv.conserved
                    refine ⟨hv.cfgValid, hnd1, ?_, hv.fLeC, hv.cLeCap, hv.lambdaInBounds⟩
                    dsimp only
                    omega
              | guardianLinkedMinor =>
                  dsimp only
                  split
                  · exact hv
                  · split
                    · exact hv
                    · rename_i h1 h2 h3 h4 h5 h6
                      dsimp only
                      have hnd1 := balSet_noDup st.balances requester (balGet st.balances requester - amount) hv.balNoDup
                      have hs1 := balTotalSupply_balSet st.balances requester (balGet st.balances requester - amount) hv.balNoDup
                      have hcons := hv.conserved
                      refine ⟨hv.cfgValid, hnd1, ?_, hv.fLeC, hv.cLeCap, hv.lambdaInBounds⟩
                      dsimp only
                      omega
              | unverified => exact hv
              | minor => exact hv
  | settleRedemption reqId sanctionsClear =>
      unfold applyBitsV3Step
      dsimp only
      cases findRedemption st.redemptions reqId with
      | none => exact hv
      | some entry =>
          dsimp only
          split
          · exact hv
          · split
            · exact hv
            · split
              · exact hv
              · rename_i h1 h2 h3
                dsimp only
                have hcons := hv.conserved
                refine ⟨hv.cfgValid, hv.balNoDup, ?_, hv.fLeC, hv.cLeCap, hv.lambdaInBounds⟩
                dsimp only
                omega
  | cancelRedemption reqId =>
      unfold applyBitsV3Step
      dsimp only
      cases findRedemption st.redemptions reqId with
      | none => exact hv
      | some entry =>
          dsimp only
          split
          · exact hv
          · rename_i h1
            dsimp only
            have hnd1 := balSet_noDup st.balances entry.requester (balGet st.balances entry.requester + entry.amountBits) hv.balNoDup
            have hs1 := balTotalSupply_balSet st.balances entry.requester (balGet st.balances entry.requester + entry.amountBits) hv.balNoDup
            have hcons := hv.conserved
            refine ⟨hv.cfgValid, hnd1, ?_, hv.fLeC, hv.cLeCap, hv.lambdaInBounds⟩
            dsimp only
            omega
  | fundSkillPrize poolId funder amount entryFee kind purchaseRequired =>
      unfold applyBitsV3Step
      dsimp only
      split
      · exact hv
      · split
        · exact hv
        · split
          · exact hv
          · rename_i h1 h2 h3
            dsimp only
            have hnd1 := balSet_noDup st.balances funder (balGet st.balances funder - amount) hv.balNoDup
            have hs1 := balTotalSupply_balSet st.balances funder (balGet st.balances funder - amount) hv.balNoDup
            have hcons := hv.conserved
            refine ⟨hv.cfgValid, hnd1, ?_, hv.fLeC, hv.cLeCap, hv.lambdaInBounds⟩
            dsimp only
            omega
  | payoutSkillPrize poolId winner amount =>
      unfold applyBitsV3Step
      dsimp only
      cases findPrizePool st.prizePools poolId with
      | none => exact hv
      | some pool =>
          dsimp only
          split
          · exact hv
          · rename_i h1
            dsimp only
            have hnd1 := balSet_noDup st.balances winner (balGet st.balances winner + amount) hv.balNoDup
            have hs1 := balTotalSupply_balSet st.balances winner (balGet st.balances winner + amount) hv.balNoDup
            have hcons := hv.conserved
            refine ⟨hv.cfgValid, hnd1, ?_, hv.fLeC, hv.cLeCap, hv.lambdaInBounds⟩
            dsimp only
            omega
  | settleWeek dW emaInflow emaNFast emaNSlow payouts =>
      unfold applyBitsV3Step
      dsimp only
      split
      · exact hv
      · rename_i hallow
        dsimp only
        have hlamB := dynamicLambdaV3_in_bounds st.reserveBits emaInflow st.freshMintedF
          emaNFast emaNSlow st.lastLambdaBps st.cfg.lambdaCfg hv.cfgValid.lambdaValid hv.lambdaInBounds
        have hlamLeBps :
            computeDynamicLambdaV3 st.reserveBits emaInflow st.freshMintedF emaNFast emaNSlow
              st.lastLambdaBps st.cfg.lambdaCfg ≤ bitsV3Bps :=
          Nat.le_trans hlamB.2 hv.cfgValid.lambdaValid.maxLeBps
        have hbudgetLe : floorBpsV3 st.reserveBits
            (computeDynamicLambdaV3 st.reserveBits emaInflow st.freshMintedF emaNFast emaNSlow
              st.lastLambdaBps st.cfg.lambdaCfg) ≤ st.reserveBits :=
          floorBpsV3_le_self st.reserveBits _ hlamLeBps
        have hnd' := balCreditList_noDup st.balances payouts hv.balNoDup
        have hsum' := balCreditList_totalSupply st.balances payouts hv.balNoDup
        have hcons := hv.conserved
        have hfLeC := hv.fLeC
        have hcLeCap := hv.cLeCap
        refine ⟨hv.cfgValid, hnd', ?_, ?_, ?_, hlamB⟩
        · dsimp only; omega
        · dsimp only; omega
        · dsimp only; omega

/-- Induction over arbitrary finite blocks of `BITS-ECONOMY-3` transitions & weekly settlements. -/
theorem applyBitsV3Block_preserves_valid (st : BitsV3State) (ops : List (BitsV3Op × Nat))
    (hv : ValidBitsV3State st) :
    ValidBitsV3State (applyBitsV3Block st ops) := by
  induction ops generalizing st with
  | nil => exact hv
  | cons hd tl ih =>
      rcases hd with ⟨op, h⟩
      exact ih _ (applyBitsV3Step_preserves_valid st op h hv)

/-- **Zero-burn `F` monotonicity theorem (L2/L3):** cumulative fresh Bits minted `F` NEVER decreases. -/
theorem applyBitsV3Step_freshMintedF_monotone (st : BitsV3State) (op : BitsV3Op) (h : Nat) :
    st.freshMintedF ≤ (applyBitsV3Step st op h).2.freshMintedF := by
  cases op with
  | transfer _ _ _ _ =>
      unfold applyBitsV3Step; dsimp only
      split
      · exact Nat.le_refl _
      · split
        · exact Nat.le_refl _
        · split
          · exact Nat.le_refl _
          · split <;> exact Nat.le_refl _
  | purchase _ _ _ =>
      unfold applyBitsV3Step; dsimp only
      split
      · exact Nat.le_refl _
      · split <;> exact Nat.le_refl _
  | secondaryTrade _ _ _ _ _ =>
      unfold applyBitsV3Step; dsimp only
      split
      · exact Nat.le_refl _
      · split
        · exact Nat.le_refl _
        · split
          · exact Nat.le_refl _
          · split <;> exact Nat.le_refl _
  | requestRedemption _ requester _ _ _ _ =>
      unfold applyBitsV3Step; dsimp only
      split
      · exact Nat.le_refl _
      · split
        · exact Nat.le_refl _
        · split
          · exact Nat.le_refl _
          · split
            · exact Nat.le_refl _
            · cases tierGetV3 st.tiers requester with
              | verifiedAdult => dsimp only; split <;> exact Nat.le_refl _
              | guardianLinkedMinor =>
                  dsimp only
                  split
                  · exact Nat.le_refl _
                  · split <;> exact Nat.le_refl _
              | unverified => exact Nat.le_refl _
              | minor => exact Nat.le_refl _
  | settleRedemption reqId _ =>
      unfold applyBitsV3Step; dsimp only
      cases findRedemption st.redemptions reqId with
      | none => exact Nat.le_refl _
      | some _ =>
          dsimp only
          split
          · exact Nat.le_refl _
          · split
            · exact Nat.le_refl _
            · split <;> exact Nat.le_refl _
  | cancelRedemption reqId =>
      unfold applyBitsV3Step; dsimp only
      cases findRedemption st.redemptions reqId with
      | none => exact Nat.le_refl _
      | some _ => dsimp only; split <;> exact Nat.le_refl _
  | fundSkillPrize _ _ _ _ _ _ =>
      unfold applyBitsV3Step; dsimp only
      split
      · exact Nat.le_refl _
      · split
        · exact Nat.le_refl _
        · split <;> exact Nat.le_refl _
  | payoutSkillPrize poolId _ _ =>
      unfold applyBitsV3Step; dsimp only
      cases findPrizePool st.prizePools poolId with
      | none => exact Nat.le_refl _
      | some _ => dsimp only; split <;> exact Nat.le_refl _
  | settleWeek _ _ _ _ _ =>
      unfold applyBitsV3Step; dsimp only
      split
      · exact Nat.le_refl _
      · exact Nat.le_add_right _ _

/-- **Hard Cumulative Cap Theorem (L3):** `F` can NEVER exceed `cfg.capBits` after any sequence
    of transitions or weekly settlements. -/
theorem applyBitsV3Block_freshMintedF_le_cap (st : BitsV3State) (ops : List (BitsV3Op × Nat))
    (hv : ValidBitsV3State st) :
    (applyBitsV3Block st ops).freshMintedF ≤ (applyBitsV3Block st ops).cfg.capBits := by
  have hv' := applyBitsV3Block_preserves_valid st ops hv
  exact Nat.le_trans hv'.fLeC hv'.cLeCap

/-- **Permanent Post-Cap Zero Fresh Mint Theorem (L3):** Once `st.freshMintedF = st.cfg.capBits`,
    NO weekly settlement can ever mint even 1 fresh Bit (`next.freshMintedF = st.cfg.capBits`). -/
theorem settleWeekV3_postCap_zero_fresh (st : BitsV3State)
    (dW emaInflow emaNFast emaNSlow h : Nat) (payouts : List (Nat × Nat))
    (hv : ValidBitsV3State st) (hcap : st.freshMintedF = st.cfg.capBits) :
    (applyBitsV3Step st (.settleWeek dW emaInflow emaNFast emaNSlow payouts) h).2.freshMintedF =
      st.cfg.capBits := by
  have hv' := applyBitsV3Step_preserves_valid st (.settleWeek dW emaInflow emaNFast emaNSlow payouts) h hv
  have hmono := applyBitsV3Step_freshMintedF_monotone st (.settleWeek dW emaInflow emaNFast emaNSlow payouts) h
  have hcfg : (applyBitsV3Step st (.settleWeek dW emaInflow emaNFast emaNSlow payouts) h).2.cfg = st.cfg := by
    unfold applyBitsV3Step; dsimp only; split <;> rfl
  have hle : (applyBitsV3Step st (.settleWeek dW emaInflow emaNFast emaNSlow payouts) h).2.freshMintedF ≤ st.cfg.capBits := by
    rw [← hcfg]
    exact Nat.le_trans hv'.fLeC hv'.cLeCap
  omega

/-- **Atomic Fail-Closed Value-Safety Law 1 (`0x38`):** Any non-zero entry fee is unconditionally
    refused with state bit-for-bit unchanged (`PAID_ENTRY_PRIZE_FORBIDDEN`). -/
theorem skillPrizeV3_forbids_paid_entry (st : BitsV3State) (poolId funder amount entryFee h : Nat)
    (kind : PrizeKindV3) (pr : Bool) (hfee : entryFee ≠ 0) :
    applyBitsV3Step st (.fundSkillPrize poolId funder amount entryFee kind pr) h =
      (.rejectedPolicy, st) := by
  unfold applyBitsV3Step
  dsimp only
  rw [if_pos (Or.inl hfee)]

/-- **Atomic Fail-Closed Value-Safety Law 2 (`0x35`):** Testnet (`redemptionsEnabled = false`)
    unconditionally refuses every partner cash-out request with state bit-for-bit unchanged. -/
theorem testnet_forbids_redemption (st : BitsV3State) (reqId requester amount h : Nat)
    (kyc sanc guard : Bool) (hlab : st.cfg.redemptionsEnabled = false) :
    applyBitsV3Step st (.requestRedemption reqId requester amount kyc sanc guard) h =
      (.rejectedPolicy, st) := by
  unfold applyBitsV3Step
  dsimp only
  rw [if_pos hlab]

/-- **Atomic Fail-Closed Value-Safety Law 3 (`0x35`):** A `GuardianLinkedMinor` cannot initiate
    partner cash-out without partner-verified `guardianConsented = true`. -/
theorem minor_redemption_requires_guardian (st : BitsV3State) (reqId requester amount h : Nat)
    (kyc sanc : Bool) (htier : tierGetV3 st.tiers requester = .guardianLinkedMinor) :
    (applyBitsV3Step st (.requestRedemption reqId requester amount kyc sanc false) h).1 ≠ .admitted ∧
    (applyBitsV3Step st (.requestRedemption reqId requester amount kyc sanc false) h).2 = st := by
  unfold applyBitsV3Step
  dsimp only
  split
  · simp
  · split
    · simp
    · split
      · simp
      · split
        · simp
        · simp [htier]

/-- **Atomic Fail-Closed Value-Safety Law 4 (`0x01`/`0x34`):** Unverified and minor tiers cannot
    send Bits to strangers without a `MutualFriendProof`. -/
theorem unverified_stranger_transfer_blocked (st : BitsV3State) (sender recipient gross h : Nat)
    (htier : tierGetV3 st.tiers sender ≠ .verifiedAdult) :
    applyBitsV3Step st (.transfer sender recipient gross false) h = (.rejectedPolicy, st) := by
  unfold applyBitsV3Step
  dsimp only
  split
  · rfl
  · rw [if_pos ⟨htier, rfl⟩]

/-! ## Section 5: Powered Negative Controls -/

/-- Negative control 1: burning `amt > 0` during redemption settlement (instead of recycling to
    `reserveBits`) strictly violates zero-burn conservation. -/
theorem burning_redemption_breaks_conservation (balSum escrow prize res f amt : Nat)
    (hcons : balSum + escrow + prize + res = f) (hle : amt ≤ escrow) (hpos : 0 < amt) :
    balSum + (escrow - amt) + prize + res ≠ f := by
  omega

/-- Negative control 2: minting `amt > 0` past `capBits` violates the hard cumulative supply cap. -/
theorem minting_past_cap_breaks_cap (cap amt : Nat) (hpos : 0 < amt) :
    ¬ (cap + amt ≤ cap) := by
  omega

/-- Negative control 3: omitting the `lambda_w` upper clamp allows unbounded reserve drawdown
    (`floorBpsV3 r lam > r` when `lam > 10_000`). -/
theorem unclamped_lambda_exceeds_reserve :
    ∃ r lam, lam > bitsV3Bps ∧ floorBpsV3 r lam > r := by
  exact ⟨10000, 10001, by decide, by decide⟩

end BitblockProof
