import SignLogCapMomentLift2752
import SignLogCapMomentStageLaws2752
import Uniform2752SignSheet15

/-! # `CERT.3.2.6`: `sheet15Flow` bridge and 4-stage conditional fresh bound `hfresh_w`

Formalizes `docs/reduction/SignerFreshArrays2752.md` §§"Applying the two successful search prices"
and "Joint loss and conditional indicators", `docs/reduction/SignerHTPrice2752.md`, and
`docs/reduction/SignerCensusEstimates2752.md` §"Fresh and repeated work (7.8.5–7.8.7)":
* **§1 (`sheet15Flow` bridge, 0 premises)**: lifts `Uniform2752.SignSheet15.sheet15` into
  `Alias29.U2752.LogCap.Price.Sheet` (`sheet15Flow`) and proves all six numeric/sheet premises
  of `stageLaws_of_sheet` unconditionally:
  `hu` (`blockRate_lt_rate15`), `hv1` (`sheet15Flow_value_ge_one`), `hY0` (`freshAff_nonneg`),
  `hρ_sum` (`widthRho_sum`), `hskip_bound` (`sheet15Flow_skip_bound`), and
  `hinner` (`sheet15Flow_hinner`, via `widthPrice_eq_sum` and the exact algebraic identity
  connecting `freshSlope`/`freshOffset` to `sheetInner`).
* **§2 (`stage_split_good_bad`, `hfresh_w_of_stages`)**: proves the per-stage good/exceptional
  split and the 4-stage backward-induction theorem (`HT2 → HT1 → HT0 → Owner`, partitioning over
  intermediate stage transcripts `τ₂, τ₁, τ₀`) discharging `hfresh_w` at `sheet15Flow`.
* **§3 (`stageLaws_sheet15`)**: specializes `stageLaws_of_sheet` to `sheet15Flow`, leaving only
  the transcript/unread-scan laws (`7.8.5.6`), skip kinematics (`7.8.5.2`), and the 4 per-stage
  search-array fiber bounds (`7.8.5.5.1–4`).
-/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf OracleComp Alias29.Contest
open Uniform2752.Digest (Mark History Place acceptance acceptance_eq)
open Uniform2752.StrictSheet (strict2752)
open Uniform2752.SignSheet15
  (S256 rate15 accept2752 widthWeight widthWeight_sum widthBlocks widthPrice
   priceQ blockRate_lt_rate15 blockRate_pow_le_priceQ
   stageBadQ stageFailQ stageA stageF ordinaryPrice hardPrice
   quotes15 valAt nextValAt skipCoeffQ skipAt y0At paidScale ownerAt gainQ lossAt)
open Uniform2754.Calls (Width)
open Finset
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

/-! ## 1. `sheet15Flow` bridge and unconditional numeric premises (0 premises) -/

/-- Lift `Uniform2752.SignSheet15.sheet15` directly into `Alias29.U2752.LogCap.Price.Sheet`. -/
def sheet15Flow : Sheet where
  value := Uniform2752.SignSheet15.sheet15.value
  skip := Uniform2752.SignSheet15.sheet15.skip
  shared := Uniform2752.SignSheet15.sheet15.shared
  owner := Uniform2752.SignSheet15.sheet15.owner
  gain := Uniform2752.SignSheet15.sheet15.gain
  loss := Uniform2752.SignSheet15.sheet15.loss
  nonneg := Uniform2752.SignSheet15.sheet15.nonneg
  start := Uniform2752.SignSheet15.sheet15.start
  step := Uniform2752.SignSheet15.sheet15.step

theorem acceptance_eq_accept2752 : acceptance = accept2752 := by
  rw [acceptance_eq]
  unfold accept2752 S256
  rfl

theorem widthWeight_eq (idx : Fin 3) : strict2752.wt idx = widthWeight idx := by
  fin_cases idx <;> decide

theorem widthIndex_eq_equiv (w : Width) : widthIndex w = widthEquiv w := by
  cases w <;> rfl

theorem sheet15Flow_value_ge_one (j : Level) : 1 ≤ sheet15Flow.value j := by
  have hq : ∀ l : Fin 15, (1 : ℚ) ≤ valAt quotes15 l := by decide +kernel
  exact_mod_cast hq j

theorem sheet15Flow_skip_bound (j : Level) :
    (rate15 : ℝ) * ((1 - acceptance + acceptance * (j.val : ℚ) / 360 : ℚ) : ℝ) *
      sheet15Flow.value j ≤ sheet15Flow.skip j := by
  refine le_of_eq ?_
  change (rate15 : ℝ) * ((1 - acceptance + acceptance * (j.val : ℚ) / 360 : ℚ) : ℝ) *
      (valAt quotes15 j : ℝ) = (skipAt quotes15 j : ℝ)
  rw [acceptance_eq_accept2752]
  unfold skipAt skipCoeffQ
  push_cast
  ring

/-- Width-dependent owner price `zWidth w = priceQ (widthBlocks (widthIndex w))`. -/
def zWidth (w : Width) : ℝ := (priceQ (widthBlocks (widthIndex w)) : ℝ)

theorem widthRho_sum : (∑ w : Width, (strict2752.wt (widthIndex w) : ℝ)) = 1 := by
  have h1 : (∑ w : Width, (strict2752.wt (widthIndex w) : ℝ)) =
      ∑ i : Fin 3, (widthWeight i : ℝ) := by
    refine Fintype.sum_equiv widthEquiv _ _ fun w => ?_
    rw [widthIndex_eq_equiv, widthWeight_eq]
  rw [h1, ← Rat.cast_sum, widthWeight_sum, Rat.cast_one]

theorem widthPrice_eq_sum :
    (∑ w : Width, (strict2752.wt (widthIndex w) : ℝ) * zWidth w) = (widthPrice : ℝ) := by
  have h1 : (∑ w : Width, (strict2752.wt (widthIndex w) : ℝ) * zWidth w) =
      ∑ i : Fin 3, ((widthWeight i * priceQ (widthBlocks i) : ℚ) : ℝ) := by
    refine Fintype.sum_equiv widthEquiv _ _ fun w => ?_
    unfold zWidth
    rw [widthIndex_eq_equiv, widthWeight_eq]
    push_cast
    rfl
  rw [h1, ← Rat.cast_sum]
  rfl

/-- Width-independent owner success multiplier `cA0Q` (so `ownerA_at w = z_w * cA0Q`). -/
def ownerCoeffA0Q : ℚ :=
  ((Uniform2752.CountScreen.data 0).multiplier : ℚ) / 10 ^ 10 + priceQ 1250000 * stageBadQ 0

/-- Width-independent owner failure multiplier `cF0Q` (so `ownerF_at w = z_w * cF0Q`). -/
def ownerCoeffF0Q : ℚ :=
  priceQ 1250000 * stageFailQ 0

def ownerA0AtQ (w : Width) : ℚ := priceQ (widthBlocks (widthIndex w)) * ownerCoeffA0Q
def ownerF0AtQ (w : Width) : ℚ := priceQ (widthBlocks (widthIndex w)) * ownerCoeffF0Q

def y0AtWidthQ (j : Level) (w : Width) : ℚ :=
  ownerA0AtQ w * priceQ 154 + ownerF0AtQ w * nextValAt quotes15 j

def y1AtWidthQ (j : Level) (w : Width) : ℚ :=
  stageA 1 * y0AtWidthQ j w + stageF 1 * nextValAt quotes15 j

def y2AtWidthQ (j : Level) (w : Width) : ℚ :=
  stageA 2 * y1AtWidthQ j w + stageF 2 * nextValAt quotes15 j

def y3AtWidthQ (j : Level) (w : Width) : ℚ :=
  stageA 3 * y2AtWidthQ j w + stageF 3 * nextValAt quotes15 j

/-- Affine slope `s_aff j` in `Y₃(w, j) = s_aff j * zWidth w + u_aff j`. -/
def freshSlopeQ (j : Level) : ℚ :=
  stageA 3 * stageA 2 * stageA 1 *
    (ownerCoeffA0Q * priceQ 154 + ownerCoeffF0Q * nextValAt quotes15 j)

/-- Affine offset `u_aff j` in `Y₃(w, j) = s_aff j * zWidth w + u_aff j`. -/
def freshOffsetQ (j : Level) : ℚ :=
  (stageA 3 * stageA 2 * stageF 1 + stageA 3 * stageF 2 + stageF 3) * nextValAt quotes15 j

def freshSlope (j : Level) : ℝ := (freshSlopeQ j : ℝ)
def freshOffset (j : Level) : ℝ := (freshOffsetQ j : ℝ)

theorem y3AtWidthQ_eq_aff (j : Level) (w : Width) :
    y3AtWidthQ j w = freshSlopeQ j * priceQ (widthBlocks (widthIndex w)) + freshOffsetQ j := by
  unfold y3AtWidthQ y2AtWidthQ y1AtWidthQ y0AtWidthQ ownerA0AtQ ownerF0AtQ freshSlopeQ freshOffsetQ
  ring

theorem y3AtWidth_eq_aff (j : Level) (w : Width) :
    (y3AtWidthQ j w : ℝ) = freshSlope j * zWidth w + freshOffset j := by
  rw [y3AtWidthQ_eq_aff]
  unfold freshSlope freshOffset zWidth
  push_cast
  rfl

theorem freshAff_nonneg (j : Level) (w : Width) :
    0 ≤ freshSlope j * zWidth w + freshOffset j := by
  rw [← y3AtWidth_eq_aff]
  have hq : ∀ l : Fin 15, ∀ i : Fin 3,
      0 ≤ freshSlopeQ l * priceQ (widthBlocks i) + freshOffsetQ l := by
    decide +kernel
  rw [y3AtWidthQ_eq_aff]
  exact_mod_cast hq j (widthIndex w)

theorem stageA_zero_eq : stageA 0 = widthPrice * ownerCoeffA0Q := by
  unfold stageA ordinaryPrice hardPrice ownerCoeffA0Q
  ring

theorem stageF_zero_eq : stageF 0 = widthPrice * ownerCoeffF0Q := by
  unfold stageF hardPrice ownerCoeffF0Q
  simp only [Fin.val_zero, Nat.zero_lt_ofNat, ↓reduceIte]
  ring

theorem freshAff_mean_eq_sheet (j : Level) :
    (rate15 : ℝ) * (acceptance : ℝ) *
      (freshSlope j * (∑ w : Width, (strict2752.wt (widthIndex w) : ℝ) * zWidth w) +
        freshOffset j) =
    sheet15Flow.gain 2 *
      (sheet15Flow.gain 1 *
        (sheet15Flow.gain 0 * sheet15Flow.owner j + sheet15Flow.loss 0 j) +
        sheet15Flow.loss 1 j) +
      sheet15Flow.loss 2 j := by
  rw [widthPrice_eq_sum, acceptance_eq_accept2752]
  change (rate15 : ℝ) * (accept2752 : ℝ) *
      ((freshSlopeQ j : ℝ) * (widthPrice : ℝ) + (freshOffsetQ j : ℝ)) =
    (gainQ 2 : ℝ) *
      ((gainQ 1 : ℝ) *
        ((gainQ 0 : ℝ) * (ownerAt 154 0 quotes15 j : ℝ) + (lossAt 0 quotes15 0 j : ℝ)) +
        (lossAt 0 quotes15 1 j : ℝ)) +
      (lossAt 0 quotes15 2 j : ℝ)
  have hq :
      rate15 * accept2752 * (freshSlopeQ j * widthPrice + freshOffsetQ j) =
      gainQ 2 * (gainQ 1 * (gainQ 0 * ownerAt 154 0 quotes15 j + lossAt 0 quotes15 0 j) +
        lossAt 0 quotes15 1 j) + lossAt 0 quotes15 2 j := by
    unfold freshSlopeQ freshOffsetQ gainQ ownerAt lossAt paidScale y0At
    rw [stageA_zero_eq, stageF_zero_eq]
    have hp0 : priceQ 0 = 1 := by decide +kernel
    rw [hp0]
    ring
  exact_mod_cast hq

/-- Unconditional `hinner` for `sheet15Flow` with `sheetInner` (0 extra premises). -/
theorem sheet15Flow_hinner {D : Finset Query}
    (fee : ℕ → (D → BitVec 256) → ℕ)
    (live : ℕ → (D → BitVec 256) → Option Level)
    (kind : ℕ → (D → BitVec 256) → Kind)
    (i : ℕ) (j : Level) :
    let t : Trace (D → BitVec 256) := ⟨fee, live, kind, sheetInner sheet15Flow fee live⟩
    weight t i j * ((rate15 : ℝ) * (acceptance : ℝ) *
      (freshSlope j * (∑ w : Width, (strict2752.wt (widthIndex w) : ℝ) * zWidth w) +
        freshOffset j)) ≤
    sheet15Flow.gain 2 * t.inner i j 2 + weight t i j * sheet15Flow.loss 2 j := by
  dsimp only
  rw [freshAff_mean_eq_sheet]
  change weight ⟨fee, live, kind, sheetInner sheet15Flow fee live⟩ i j * _ ≤
    sheet15Flow.gain 2 * sheetInner sheet15Flow fee live i j 2 +
    weight ⟨fee, live, kind, sheetInner sheet15Flow fee live⟩ i j * sheet15Flow.loss 2 j
  unfold sheetInner
  dsimp only
  have hw : weight ⟨fee, live, kind, sheetInner sheet15Flow fee live⟩ i j =
      𝔼 x, if live i x = some j then blockRate BUDGET_SIGN ^ fee i x else 0 := rfl
  rw [hw]
  exact le_of_eq (by ring)

/-! ## 2. Per-stage good/exceptional split and 4-stage backward induction (`hfresh_w_of_stages`) -/

/-- Good/exceptional split on one stage (`SignerFreshArrays2752.md` §"Joint loss and conditional
indicators"): splits a nonnegative cost `f` into `Good` (bounded by `ordBound`) and `¬ Good`
(bounded by `hardBound * badMass` with `badMass ≤ badCap`). -/
theorem stage_split_good_bad {X : Type} [Fintype X] (E Good : X → Prop)
    (f : X → ℝ) (ordBound hardBound badCap : ℝ)
    (hhard0 : 0 ≤ hardBound)
    (hord : (𝔼 x : X, if E x ∧ Good x then f x else 0) ≤
      ordBound * (𝔼 x : X, if E x then (1 : ℝ) else 0))
    (hbad_pt : ∀ x, E x → ¬ Good x → f x ≤ hardBound)
    (hbad_mass : (𝔼 x : X, if E x ∧ ¬ Good x then (1 : ℝ) else 0) ≤
      badCap * (𝔼 x : X, if E x then (1 : ℝ) else 0)) :
    (𝔼 x : X, if E x then f x else 0) ≤
    (ordBound + hardBound * badCap) * (𝔼 x : X, if E x then (1 : ℝ) else 0) := by
  have hsplit : (𝔼 x : X, if E x then f x else 0) =
      (𝔼 x : X, if E x ∧ Good x then f x else 0) +
      (𝔼 x : X, if E x ∧ ¬ Good x then f x else 0) := by
    rw [← Finset.expect_add_distrib]
    refine Finset.expect_congr rfl fun x _ => ?_
    by_cases hE : E x <;> by_cases hG : Good x <;> simp [hE, hG]
  have hbad : (𝔼 x : X, if E x ∧ ¬ Good x then f x else 0) ≤
      hardBound * (𝔼 x : X, if E x ∧ ¬ Good x then (1 : ℝ) else 0) := by
    rw [Finset.mul_expect]
    refine Finset.expect_le_expect fun x _ => ?_
    by_cases h : E x ∧ ¬ Good x
    · simp only [if_pos h, mul_one]
      exact hbad_pt x h.1 h.2
    · simp only [if_neg h, mul_zero, le_rfl]
  rw [hsplit, add_mul, mul_assoc]
  exact add_le_add hord (hbad.trans (mul_le_mul_of_nonneg_left hbad_mass hhard0))

/-- Proves `hfresh_w` on a transcript fiber `c` and width `w` at `sheet15Flow` by 4-stage
backward induction (`HT2 → HT1 → HT0 → Owner`, partitioning over intermediate transcripts
`τ₂, τ₁, τ₀`) (`SignerFreshArrays2752.md`, `CERT.3.2.6`). -/
theorem hfresh_w_of_stages {D : Finset Query} {T T₂ T₁ T₀ : Type}
    [Fintype T₂] [Fintype T₁] [Fintype T₀]
    (t : Trace (D → BitVec 256)) {i : ℕ} {j : Level}
    (τ : (D → BitVec 256) → T) (c : T) (q₀ : D) (b₀ : ℕ)
    (mark : Mark) (fs : History Place) (widthOf : (D → BitVec 256) → Width) (w : Width)
    (τ₂ : (D → BitVec 256) → T₂)
    (τ₁ : (D → BitVec 256) → T₁)
    (τ₀ : (D → BitVec 256) → T₀)
    (succ3 succ2 succ1 succ0 : (D → BitVec 256) → Prop)
    (cost3 cost2 cost1 cost0 termCost : (D → BitVec 256) → ℕ)
    (hfresh_fee : ∀ h, τ h = c → t.live i h = some j → t.kind i h = .fresh → widthOf h = w →
      Uniform2752.PhysSelect.kind mark fs (h q₀) = .fresh w ∧
      t.fee (i + 1) h ≤ b₀ + 1 + cost3 h + cost2 h + cost1 h + cost0 h + termCost h ∧
      (¬ succ3 h → cost2 h = 0 ∧ cost1 h = 0 ∧ cost0 h = 0 ∧ termCost h = 0 ∧
        (t.live (i + 1) h).elim 1 sheet15Flow.value ≤ (nextValAt quotes15 j : ℝ)) ∧
      (succ3 h → ¬ succ2 h → cost1 h = 0 ∧ cost0 h = 0 ∧ termCost h = 0 ∧
        (t.live (i + 1) h).elim 1 sheet15Flow.value ≤ (nextValAt quotes15 j : ℝ)) ∧
      (succ3 h → succ2 h → ¬ succ1 h → cost0 h = 0 ∧ termCost h = 0 ∧
        (t.live (i + 1) h).elim 1 sheet15Flow.value ≤ (nextValAt quotes15 j : ℝ)) ∧
      (succ3 h → succ2 h → succ1 h → ¬ succ0 h → termCost h = 0 ∧
        (t.live (i + 1) h).elim 1 sheet15Flow.value ≤ (nextValAt quotes15 j : ℝ)) ∧
      (succ3 h → succ2 h → succ1 h → succ0 h → termCost h ≤ 154 ∧ t.live (i + 1) h = none))
    (hstage0 : ∀ d₀ : T₀,
      let R := blockRate BUDGET_SIGN
      let E₀ := fun h => τ h = c ∧ t.live i h = some j ∧ t.kind i h = .fresh ∧
        widthOf h = w ∧ succ3 h ∧ succ2 h ∧ succ1 h
      (𝔼 h : D → BitVec 256, if τ₀ h = d₀ then
        (if E₀ h then
          R ^ cost0 h * (if succ0 h then (priceQ 154 : ℝ) else (nextValAt quotes15 j : ℝ))
         else 0) else 0) ≤
      (y0AtWidthQ j w : ℝ) *
        (𝔼 h : D → BitVec 256, if τ₀ h = d₀ then (if E₀ h then (1 : ℝ) else 0) else 0))
    (hstage1 : ∀ d₁ : T₁,
      let R := blockRate BUDGET_SIGN
      let E₁ := fun h => τ h = c ∧ t.live i h = some j ∧ t.kind i h = .fresh ∧
        widthOf h = w ∧ succ3 h ∧ succ2 h
      (𝔼 h : D → BitVec 256, if τ₁ h = d₁ then
        (if E₁ h then
          R ^ cost1 h * (if succ1 h then (y0AtWidthQ j w : ℝ) else (nextValAt quotes15 j : ℝ))
         else 0) else 0) ≤
      (y1AtWidthQ j w : ℝ) *
        (𝔼 h : D → BitVec 256, if τ₁ h = d₁ then (if E₁ h then (1 : ℝ) else 0) else 0))
    (hstage2 : ∀ d₂ : T₂,
      let R := blockRate BUDGET_SIGN
      let E₂ := fun h => τ h = c ∧ t.live i h = some j ∧ t.kind i h = .fresh ∧
        widthOf h = w ∧ succ3 h
      (𝔼 h : D → BitVec 256, if τ₂ h = d₂ then
        (if E₂ h then
          R ^ cost2 h * (if succ2 h then (y1AtWidthQ j w : ℝ) else (nextValAt quotes15 j : ℝ))
         else 0) else 0) ≤
      (y2AtWidthQ j w : ℝ) *
        (𝔼 h : D → BitVec 256, if τ₂ h = d₂ then (if E₂ h then (1 : ℝ) else 0) else 0))
    (hstage3 :
      let R := blockRate BUDGET_SIGN
      let E₃ := fun h => τ h = c ∧ t.live i h = some j ∧ t.kind i h = .fresh ∧ widthOf h = w
      (𝔼 h : D → BitVec 256, if E₃ h then
        R ^ cost3 h * (if succ3 h then (y2AtWidthQ j w : ℝ) else (nextValAt quotes15 j : ℝ))
       else 0) ≤
      (y3AtWidthQ j w : ℝ) *
        (𝔼 h : D → BitVec 256, if τ h = c ∧
          Uniform2752.PhysSelect.kind mark fs (h q₀) = .fresh w then (1 : ℝ) else 0))
    (hconst0 : ∀ d₀ h₁ h₂, τ₀ h₁ = d₀ → τ₀ h₂ = d₀ →
      cost3 h₁ = cost3 h₂ ∧ cost2 h₁ = cost2 h₂ ∧ cost1 h₁ = cost1 h₂)
    (hconst1 : ∀ d₁ h₁ h₂, τ₁ h₁ = d₁ → τ₁ h₂ = d₁ →
      cost3 h₁ = cost3 h₂ ∧ cost2 h₁ = cost2 h₂)
    (hconst2 : ∀ d₂ h₁ h₂, τ₂ h₁ = d₂ → τ₂ h₂ = d₂ →
      cost3 h₁ = cost3 h₂) :
    (𝔼 h : D → BitVec 256, if τ h = c then
      (if t.live i h = some j ∧ t.kind i h = .fresh ∧ widthOf h = w
       then quote sheet15Flow t (i + 1) h else 0) else 0) ≤
    (blockRate BUDGET_SIGN ^ b₀ * (rate15 : ℝ) * (freshSlope j * zWidth w + freshOffset j)) *
      (𝔼 h : D → BitVec 256,
        if τ h = c ∧ Uniform2752.PhysSelect.kind mark fs (h q₀) = .fresh w
        then (1 : ℝ) else 0) := by
  let R := blockRate BUDGET_SIGN
  have hR1 : 1 ≤ R := blockRate_one _
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  have hr15 : R ≤ (rate15 : ℝ) := le_of_lt blockRate_lt_rate15
  have hr15_0 : (0 : ℝ) ≤ (rate15 : ℝ) := hR0.trans hr15
  have hbase0 : 0 ≤ R ^ b₀ * (rate15 : ℝ) := mul_nonneg (pow_nonneg hR0 _) hr15_0
  have hterm154 : R ^ 154 ≤ (priceQ 154 : ℝ) := blockRate_pow_le_priceQ (by decide)
  let E₃ := fun h : D → BitVec 256 =>
    τ h = c ∧ t.live i h = some j ∧ t.kind i h = .fresh ∧ widthOf h = w
  let E₂ := fun h : D → BitVec 256 =>
    τ h = c ∧ t.live i h = some j ∧ t.kind i h = .fresh ∧ widthOf h = w ∧ succ3 h
  let E₁ := fun h : D → BitVec 256 =>
    τ h = c ∧ t.live i h = some j ∧ t.kind i h = .fresh ∧ widthOf h = w ∧ succ3 h ∧ succ2 h
  let E₀ := fun h : D → BitVec 256 =>
    τ h = c ∧ t.live i h = some j ∧ t.kind i h = .fresh ∧ widthOf h = w ∧
      succ3 h ∧ succ2 h ∧ succ1 h
  let v : ℝ := (nextValAt quotes15 j : ℝ)
  have hstep_pt :
      (𝔼 h : D → BitVec 256, if τ h = c then
        (if t.live i h = some j ∧ t.kind i h = .fresh ∧ widthOf h = w
         then quote sheet15Flow t (i + 1) h else 0) else 0) ≤
      (R ^ b₀ * (rate15 : ℝ)) *
        (𝔼 h : D → BitVec 256,
          if E₃ h then
            R ^ cost3 h * (if succ3 h then
              R ^ cost2 h * (if succ2 h then
                R ^ cost1 h * (if succ1 h then
                  R ^ cost0 h * (if succ0 h then (priceQ 154 : ℝ) else v)
                else v)
              else v)
            else v)
          else 0) := by
    rw [Finset.mul_expect]
    refine Finset.expect_le_expect fun h _ => ?_
    by_cases hE : E₃ h
    · obtain ⟨hc, hl, hk, hw⟩ := hE
      obtain ⟨_, hfee, hf3, hf2, hf1, hf0, hs0⟩ := hfresh_fee h hc hl hk hw
      simp only [if_pos hc, if_pos (And.intro hl (And.intro hk hw)),
        if_pos (And.intro hc (And.intro hl (And.intro hk hw)))]
      unfold quote spent
      have hsp0 : R ^ t.fee (i + 1) h ≤
          (R ^ b₀ * (rate15 : ℝ)) *
            (R ^ cost3 h * R ^ cost2 h * R ^ cost1 h * R ^ cost0 h * R ^ termCost h) := by
        calc
          R ^ t.fee (i + 1) h
              ≤ R ^ (b₀ + 1 + cost3 h + cost2 h + cost1 h + cost0 h + termCost h) :=
                pow_le_pow_right₀ hR1 hfee
          _ = (R ^ b₀ * R) * (R ^ cost3 h * R ^ cost2 h * R ^ cost1 h * R ^ cost0 h * R ^ termCost h) := by
                simp only [pow_add, pow_one]; ring
          _ ≤ (R ^ b₀ * (rate15 : ℝ)) *
                (R ^ cost3 h * R ^ cost2 h * R ^ cost1 h * R ^ cost0 h * R ^ termCost h) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr15 (pow_nonneg hR0 _))
                  (by positivity)
      have hv0 : 0 ≤ (t.live (i + 1) h).elim 1 sheet15Flow.value := by
        cases t.live (i + 1) h with
        | none => exact zero_le_one
        | some k => exact zero_le_one.trans (sheet15Flow_value_ge_one k)
      refine (mul_le_mul_of_nonneg_right hsp0 hv0).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hbase0
      by_cases h3 : succ3 h
      · simp only [if_pos h3]
        by_cases h2 : succ2 h
        · simp only [if_pos h2]
          by_cases h1 : succ1 h
          · simp only [if_pos h1]
            by_cases h0 : succ0 h
            · simp only [if_pos h0]
              obtain ⟨htc, hnone⟩ := hs0 h3 h2 h1 h0
              rw [hnone]
              simp only [Option.elim_none, mul_one]
              have ht : R ^ termCost h ≤ (priceQ 154 : ℝ) :=
                (pow_le_pow_right₀ hR1 htc).trans hterm154
              have hprod : R ^ cost3 h * R ^ cost2 h * R ^ cost1 h * R ^ cost0 h * R ^ termCost h ≤
                  R ^ cost3 h * R ^ cost2 h * R ^ cost1 h * R ^ cost0 h * (priceQ 154 : ℝ) :=
                mul_le_mul_of_nonneg_left ht (by positivity)
              linarith
            · simp only [if_neg h0]
              obtain ⟨htc, hvl⟩ := hf0 h3 h2 h1 h0
              rw [htc, pow_zero, mul_one]
              have hprod : R ^ cost3 h * R ^ cost2 h * R ^ cost1 h * R ^ cost0 h *
                  (t.live (i + 1) h).elim 1 sheet15Flow.value ≤
                  R ^ cost3 h * R ^ cost2 h * R ^ cost1 h * R ^ cost0 h * v :=
                mul_le_mul_of_nonneg_left hvl (by positivity)
              linarith
          · simp only [if_neg h1]
            obtain ⟨hc0, htc, hvl⟩ := hf1 h3 h2 h1
            rw [hc0, htc, pow_zero, mul_one, mul_one]
            have hprod : R ^ cost3 h * R ^ cost2 h * R ^ cost1 h *
                (t.live (i + 1) h).elim 1 sheet15Flow.value ≤
                R ^ cost3 h * R ^ cost2 h * R ^ cost1 h * v :=
              mul_le_mul_of_nonneg_left hvl (by positivity)
            linarith
        · simp only [if_neg h2]
          obtain ⟨hc1, hc0, htc, hvl⟩ := hf2 h3 h2
          rw [hc1, hc0, htc, pow_zero, mul_one, mul_one, mul_one]
          have hprod : R ^ cost3 h * R ^ cost2 h * (t.live (i + 1) h).elim 1 sheet15Flow.value ≤
              R ^ cost3 h * R ^ cost2 h * v :=
            mul_le_mul_of_nonneg_left hvl (by positivity)
          linarith
      · simp only [if_neg h3]
        obtain ⟨hc2, hc1, hc0, htc, hvl⟩ := hf3 h3
        rw [hc2, hc1, hc0, htc, pow_zero, mul_one, mul_one, mul_one, mul_one]
        exact mul_le_mul_of_nonneg_left hvl (pow_nonneg hR0 _)
    · by_cases hc : τ h = c
      · have hnot : ¬ (t.live i h = some j ∧ t.kind i h = .fresh ∧ widthOf h = w) :=
          fun h' => hE ⟨hc, h'⟩
        simp only [if_pos hc, if_neg hnot, if_neg hE, mul_zero, le_rfl]
      · simp only [if_neg hc, if_neg hE, mul_zero, le_rfl]
  -- Collapse Stage 0 (Owner) over τ₀ fibers
  have hfold0 :
      (𝔼 h : D → BitVec 256,
        if E₃ h then
          R ^ cost3 h * (if succ3 h then
            R ^ cost2 h * (if succ2 h then
              R ^ cost1 h * (if succ1 h then
                R ^ cost0 h * (if succ0 h then (priceQ 154 : ℝ) else v)
              else v)
            else v)
          else v)
        else 0) ≤
      (𝔼 h : D → BitVec 256,
        if E₃ h then
          R ^ cost3 h * (if succ3 h then
            R ^ cost2 h * (if succ2 h then
              R ^ cost1 h * (if succ1 h then (y0AtWidthQ j w : ℝ) else v)
            else v)
          else v)
        else 0) := by
    rw [expect_partition τ₀, expect_partition τ₀]
    refine Finset.sum_le_sum fun d₀ _ => ?_
    by_cases hne : ∃ h, τ₀ h = d₀
    · obtain ⟨h₀, hh₀⟩ := hne
      let C₀ : ℝ := R ^ cost3 h₀ * R ^ cost2 h₀ * R ^ cost1 h₀
      have hC₀ : 0 ≤ C₀ := by positivity
      have hdiff :
          (𝔼 h : D → BitVec 256, if τ₀ h = d₀ then
            (if E₃ h then R ^ cost3 h * (if succ3 h then R ^ cost2 h * (if succ2 h then
              R ^ cost1 h * (if succ1 h then
                R ^ cost0 h * (if succ0 h then (priceQ 154 : ℝ) else v) else v) else v) else v)
             else 0) else 0) -
          (𝔼 h : D → BitVec 256, if τ₀ h = d₀ then
            (if E₃ h then R ^ cost3 h * (if succ3 h then R ^ cost2 h * (if succ2 h then
              R ^ cost1 h * (if succ1 h then (y0AtWidthQ j w : ℝ) else v) else v) else v)
             else 0) else 0) =
          C₀ * ((𝔼 h : D → BitVec 256, if τ₀ h = d₀ then
            (if E₀ h then R ^ cost0 h * (if succ0 h then (priceQ 154 : ℝ) else v) else 0) else 0) -
            (y0AtWidthQ j w : ℝ) *
              (𝔼 h : D → BitVec 256, if τ₀ h = d₀ then (if E₀ h then (1 : ℝ) else 0) else 0)) := by
        rw [Finset.mul_expect, ← Finset.expect_sub_distrib, ← Finset.expect_sub_distrib,
          Finset.mul_expect]
        refine Finset.expect_congr rfl fun h _ => ?_
        by_cases hd : τ₀ h = d₀
        · obtain ⟨hc3, hc2, hc1⟩ := hconst0 d₀ h h₀ hd hh₀
          by_cases hE : E₃ h
          · by_cases h3 : succ3 h
            · by_cases h2 : succ2 h
              · by_cases h1 : succ1 h
                · have hE0 : E₀ h := ⟨hE.1, hE.2.1, hE.2.2.1, hE.2.2.2, h3, h2, h1⟩
                  simp only [if_pos hd, if_pos hE, if_pos h3, if_pos h2, if_pos h1, if_pos hE0,
                    hc3, hc2, hc1, C₀, mul_one]
                  ring
                · have hE0 : ¬ E₀ h := fun x => h1 x.2.2.2.2.2.2
                  simp [hd, hE, h3, h2, h1, hE0]
              · have hE0 : ¬ E₀ h := fun x => h2 x.2.2.2.2.2.1
                simp [hd, hE, h3, h2, hE0]
            · have hE0 : ¬ E₀ h := fun x => h3 x.2.2.2.2.1
              simp [hd, hE, h3, hE0]
          · have hE0 : ¬ E₀ h := fun x => hE ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1⟩
            simp [hd, hE, hE0]
        · simp [hd]
      have h0 := hstage0 d₀
      have hle : C₀ * ((𝔼 h : D → BitVec 256, if τ₀ h = d₀ then
            (if E₀ h then R ^ cost0 h * (if succ0 h then (priceQ 154 : ℝ) else v) else 0) else 0) -
            (y0AtWidthQ j w : ℝ) *
              (𝔼 h : D → BitVec 256, if τ₀ h = d₀ then (if E₀ h then (1 : ℝ) else 0) else 0)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hC₀ (sub_nonpos.mpr h0)
      linarith
    · push_neg at hne
      simp [hne]
  -- Collapse Stage 1 (HT0) over τ₁ fibers
  have hfold1 :
      (𝔼 h : D → BitVec 256,
        if E₃ h then
          R ^ cost3 h * (if succ3 h then
            R ^ cost2 h * (if succ2 h then
              R ^ cost1 h * (if succ1 h then (y0AtWidthQ j w : ℝ) else v)
            else v)
          else v)
        else 0) ≤
      (𝔼 h : D → BitVec 256,
        if E₃ h then
          R ^ cost3 h * (if succ3 h then
            R ^ cost2 h * (if succ2 h then (y1AtWidthQ j w : ℝ) else v)
          else v)
        else 0) := by
    rw [expect_partition τ₁, expect_partition τ₁]
    refine Finset.sum_le_sum fun d₁ _ => ?_
    by_cases hne : ∃ h, τ₁ h = d₁
    · obtain ⟨h₁, hh₁⟩ := hne
      let C₁ : ℝ := R ^ cost3 h₁ * R ^ cost2 h₁
      have hC₁ : 0 ≤ C₁ := by positivity
      have hdiff :
          (𝔼 h : D → BitVec 256, if τ₁ h = d₁ then
            (if E₃ h then R ^ cost3 h * (if succ3 h then R ^ cost2 h * (if succ2 h then
              R ^ cost1 h * (if succ1 h then (y0AtWidthQ j w : ℝ) else v) else v) else v)
             else 0) else 0) -
          (𝔼 h : D → BitVec 256, if τ₁ h = d₁ then
            (if E₃ h then R ^ cost3 h * (if succ3 h then R ^ cost2 h * (if succ2 h then
              (y1AtWidthQ j w : ℝ) else v) else v)
             else 0) else 0) =
          C₁ * ((𝔼 h : D → BitVec 256, if τ₁ h = d₁ then
            (if E₁ h then R ^ cost1 h * (if succ1 h then (y0AtWidthQ j w : ℝ) else v) else 0) else 0) -
            (y1AtWidthQ j w : ℝ) *
              (𝔼 h : D → BitVec 256, if τ₁ h = d₁ then (if E₁ h then (1 : ℝ) else 0) else 0)) := by
        rw [Finset.mul_expect, ← Finset.expect_sub_distrib, ← Finset.expect_sub_distrib,
          Finset.mul_expect]
        refine Finset.expect_congr rfl fun h _ => ?_
        by_cases hd : τ₁ h = d₁
        · obtain ⟨hc3, hc2⟩ := hconst1 d₁ h h₁ hd hh₁
          by_cases hE : E₃ h
          · by_cases h3 : succ3 h
            · by_cases h2 : succ2 h
              · have hE1 : E₁ h := ⟨hE.1, hE.2.1, hE.2.2.1, hE.2.2.2, h3, h2⟩
                simp only [if_pos hd, if_pos hE, if_pos h3, if_pos h2, if_pos hE1,
                  hc3, hc2, C₁, mul_one]
                ring
              · have hE1 : ¬ E₁ h := fun x => h2 x.2.2.2.2.2
                simp [hd, hE, h3, h2, hE1]
            · have hE1 : ¬ E₁ h := fun x => h3 x.2.2.2.2.1
              simp [hd, hE, h3, hE1]
          · have hE1 : ¬ E₁ h := fun x => hE ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1⟩
            simp [hd, hE, hE1]
        · simp [hd]
      have h1 := hstage1 d₁
      have hle := mul_nonpos_of_nonneg_of_nonpos hC₁ (sub_nonpos.mpr h1)
      linarith
    · push_neg at hne
      simp [hne]
  -- Collapse Stage 2 (HT1) over τ₂ fibers
  have hfold2 :
      (𝔼 h : D → BitVec 256,
        if E₃ h then
          R ^ cost3 h * (if succ3 h then
            R ^ cost2 h * (if succ2 h then (y1AtWidthQ j w : ℝ) else v)
          else v)
        else 0) ≤
      (𝔼 h : D → BitVec 256,
        if E₃ h then
          R ^ cost3 h * (if succ3 h then (y2AtWidthQ j w : ℝ) else v)
        else 0) := by
    rw [expect_partition τ₂, expect_partition τ₂]
    refine Finset.sum_le_sum fun d₂ _ => ?_
    by_cases hne : ∃ h, τ₂ h = d₂
    · obtain ⟨h₂, hh₂⟩ := hne
      let C₂ : ℝ := R ^ cost3 h₂
      have hC₂ : 0 ≤ C₂ := by positivity
      have hdiff :
          (𝔼 h : D → BitVec 256, if τ₂ h = d₂ then
            (if E₃ h then R ^ cost3 h * (if succ3 h then
              R ^ cost2 h * (if succ2 h then (y1AtWidthQ j w : ℝ) else v) else v)
             else 0) else 0) -
          (𝔼 h : D → BitVec 256, if τ₂ h = d₂ then
            (if E₃ h then R ^ cost3 h * (if succ3 h then (y2AtWidthQ j w : ℝ) else v)
             else 0) else 0) =
          C₂ * ((𝔼 h : D → BitVec 256, if τ₂ h = d₂ then
            (if E₂ h then R ^ cost2 h * (if succ2 h then (y1AtWidthQ j w : ℝ) else v) else 0) else 0) -
            (y2AtWidthQ j w : ℝ) *
              (𝔼 h : D → BitVec 256, if τ₂ h = d₂ then (if E₂ h then (1 : ℝ) else 0) else 0)) := by
        rw [Finset.mul_expect, ← Finset.expect_sub_distrib, ← Finset.expect_sub_distrib,
          Finset.mul_expect]
        refine Finset.expect_congr rfl fun h _ => ?_
        by_cases hd : τ₂ h = d₂
        · have hc3 := hconst2 d₂ h h₂ hd hh₂
          by_cases hE : E₃ h
          · by_cases h3 : succ3 h
            · have hE2 : E₂ h := ⟨hE.1, hE.2.1, hE.2.2.1, hE.2.2.2, h3⟩
              simp only [if_pos hd, if_pos hE, if_pos h3, if_pos hE2, hc3, C₂, mul_one]
              ring
            · have hE2 : ¬ E₂ h := fun x => h3 x.2.2.2.2
              simp [hd, hE, h3, hE2]
          · have hE2 : ¬ E₂ h := fun x => hE ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1⟩
            simp [hd, hE, hE2]
        · simp [hd]
      have h2 := hstage2 d₂
      have hle := mul_nonpos_of_nonneg_of_nonpos hC₂ (sub_nonpos.mpr h2)
      linarith
    · push_neg at hne
      simp [hne]
  -- Combine all 4 stages
  have hall : (𝔼 h : D → BitVec 256,
      if E₃ h then
        R ^ cost3 h * (if succ3 h then
          R ^ cost2 h * (if succ2 h then
            R ^ cost1 h * (if succ1 h then
              R ^ cost0 h * (if succ0 h then (priceQ 154 : ℝ) else v)
            else v)
          else v)
        else v)
      else 0) ≤
      (freshSlope j * zWidth w + freshOffset j) *
        (𝔼 h : D → BitVec 256,
          if τ h = c ∧ Uniform2752.PhysSelect.kind mark fs (h q₀) = .fresh w
          then (1 : ℝ) else 0) := by
    rw [← y3AtWidth_eq_aff]
    exact ((hfold0.trans hfold1).trans hfold2).trans hstage3
  calc
    _ ≤ (R ^ b₀ * (rate15 : ℝ)) * _ := hstep_pt
    _ ≤ (R ^ b₀ * (rate15 : ℝ)) * ((freshSlope j * zWidth w + freshOffset j) * _) :=
        mul_le_mul_of_nonneg_left hall hbase0
    _ = (R ^ b₀ * (rate15 : ℝ) * (freshSlope j * zWidth w + freshOffset j)) * _ := by ring

/-! ## 3. Specialized `StageLaws sheet15Flow` assembly -/

/-- Specializes `stageLaws_of_sheet` to `sheet15Flow` at `u = rate15`, discharging all six
numeric/sheet premises (`hu`, `hv1`, `hY0`, `hρ_sum`, `hskip_bound`, `hinner`) with 0 premises. -/
theorem stageLaws_sheet15 {D : Finset Query} {T : Type} [Fintype T]
    (fee0 : (D → BitVec 256) → ℕ) (stepFee : ℕ → (D → BitVec 256) → ℕ)
    (live0 : (D → BitVec 256) → Option Level)
    (nextLive : ℕ → (D → BitVec 256) → Level → Option Level)
    (kind : ℕ → (D → BitVec 256) → Kind)
    (τ : ℕ → Level → (D → BitVec 256) → T)
    (q₀ : ℕ → Level → T → D) (b₀ : ℕ → Level → T → ℕ)
    (mark : ℕ → Level → T → Mark) (fs : ℕ → Level → T → History Place)
    (widthOf : ℕ → Level → (D → BitVec 256) → Width)
    (hinv : ∀ i j c h a, τ i j h = c ↔ τ i j (Function.update h (q₀ i j c) a) = c)
    (hconst : ∀ i j c,
      (∃ h, τ i j h = c ∧ segmentLive live0 nextLive i h = some j) →
      ∀ h, τ i j h = c → segmentLive live0 nextLive i h = some j)
    (hlive : ∀ i j c h, τ i j h = c → segmentLive live0 nextLive i h = some j →
      (fs i j c).length = j.val ∧
      segmentFee fee0 stepFee (segmentLive live0 nextLive) i h = b₀ i j c)
    (hskip_kind : ∀ i, i < 2^25 → ∀ j c h, τ i j h = c →
      segmentLive live0 nextLive i h = some j → kind i h = .skip →
      Uniform2752.PhysSelect.kind (mark i j c) (fs i j c) (h (q₀ i j c)) = .skip ∧
      segmentFee fee0 stepFee (segmentLive live0 nextLive) (i + 1) h ≤ b₀ i j c + 1 ∧
      (segmentLive live0 nextLive (i + 1) h = none ∨
       segmentLive live0 nextLive (i + 1) h = some j))
    (hfresh_w : ∀ i, i < 2^25 → ∀ j c (w : Width),
      (∃ h, τ i j h = c ∧ segmentLive live0 nextLive i h = some j) →
      let live := segmentLive live0 nextLive
      let fee := segmentFee fee0 stepFee live
      let t : Trace (D → BitVec 256) := ⟨fee, live, kind, sheetInner sheet15Flow fee live⟩
      (𝔼 h : D → BitVec 256, if τ i j h = c then
        (if live i h = some j ∧ kind i h = .fresh ∧ widthOf i j h = w
         then quote sheet15Flow t (i + 1) h else 0) else 0) ≤
      (blockRate BUDGET_SIGN ^ b₀ i j c * (rate15 : ℝ) * (freshSlope j * zWidth w + freshOffset j)) *
        (𝔼 h : D → BitVec 256,
          if τ i j h = c ∧
            Uniform2752.PhysSelect.kind (mark i j c) (fs i j c) (h (q₀ i j c)) = .fresh w
          then (1 : ℝ) else 0)) :
    let live := segmentLive live0 nextLive
    let fee := segmentFee fee0 stepFee live
    StageLaws sheet15Flow ⟨fee, live, kind, sheetInner sheet15Flow fee live⟩ :=
  stageLaws_of_sheet sheet15Flow fee0 stepFee live0 nextLive kind τ q₀ b₀ mark fs widthOf
    (rate15 : ℝ) (fun _ => freshSlope) (fun _ => freshOffset) (fun _ _ => zWidth)
    (le_of_lt blockRate_lt_rate15) sheet15Flow_value_ge_one (fun _ => freshAff_nonneg)
    widthRho_sum hinv hconst hlive hskip_kind sheet15Flow_skip_bound hfresh_w
    (fun i _ j => sheet15Flow_hinner _ _ kind i j)

#print axioms acceptance_eq_accept2752
#print axioms sheet15Flow_value_ge_one
#print axioms sheet15Flow_skip_bound
#print axioms widthRho_sum
#print axioms widthPrice_eq_sum
#print axioms y3AtWidth_eq_aff
#print axioms freshAff_nonneg
#print axioms freshAff_mean_eq_sheet
#print axioms sheet15Flow_hinner
#print axioms stage_split_good_bad
#print axioms hfresh_w_of_stages
#print axioms stageLaws_sheet15

end
end Alias29.U2752.LogCap.Price
