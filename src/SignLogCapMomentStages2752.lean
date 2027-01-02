import SignLogCapMomentFreshConcrete2752

/-! # `CERT.3.2.6.1–4`: `hstage0..hstage3` against `SignLogCapMomentTraceData2752`

Connects the concrete signing trace (`SignLogCapMomentTraceData2752` +
`SignLogCapMomentFreshConcrete2752`: `transcript`, `liveAt`, `kindAt`, `widthAt`, `τHT0..2`,
`costOwn`, `costHT0..2`) to the unconditional ideal/residue-density search bounds:
* **§1 (`hardPrice_ge_pow`, `stage_succ_fail_split`)**: proves the hard block exponential bounds
  for all 4 stages (`widthBlocks + 1250000`, `1870411`, `2210765`, `2100739`) and the generic
  success/failure + good/exceptional fiber decomposition.
* **§2 (`hstage0_of_coupling`, `CERT.3.2.6.1` — Owner)**: consumes `owner_ideal_bound w`
  (exact uniform residues `b = 1`), whole-cache hard bound `widthBlocks + 1250000`, and
  `stageBadQ 0` / `stageFailQ 0` defect masses to prove `hstage0` on every `τHT0` fiber.
* **§3 (`hstage1_of_coupling`, `CERT.3.2.6.2` — HT0)**: consumes `ht0_salt_step_density_bound`
  with residue-density factor `b ≤ htResidueDensity`, hard bound `1870411`, and `stageBadQ 1` /
  `stageFailQ 1` defect masses to prove `hstage1` on every `τHT1` fiber.
* **§4 (`hstage2_of_coupling`, `CERT.3.2.6.3` — HT1)**: consumes `ht1_salt_step_density_bound`
  with `b ≤ htResidueDensity`, hard bound `2210765`, and `stageBadQ 2` / `stageBadQ 2 + stageVetoQ 2`
  to prove `hstage2` on every `τHT2` fiber.
* **§5 (`hstage3_of_coupling`, `CERT.3.2.6.4` — HT2)**: consumes `ht2_salt_step_density_bound`
  with `b ≤ htResidueDensity`, hard bound `2100739`, and `stageBadQ 3` / `stageBadQ 3 + stageVetoQ 3`
  to prove `hstage3` on the scan fiber `c`.
* **§6 (`hfresh_w_of_couplings`)**: wires `hstage0..3_of_coupling` into `hfresh_w_concrete`.
-/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf OracleComp Alias29.Contest Alias29.SearchCost
open ShrincsGolfCandidate.Match
open Uniform2752.Digest (Mark History Place)
open Uniform2752.ChildRepair
open Uniform2752.SignSheet15
  (priceQ widthBlocks ordinaryPrice hardPrice stageBadQ stageFailQ stageVetoQ
   stageA stageF quotes15 nextValAt rate15 blockRate_pow_le_priceQ)
open Uniform2754.Calls (Width)
open Finset
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
open Classical

/-! ## 1. Hard block exponential bounds and success/failure fiber split -/

theorem owner_hard_pow_le (w : Width) :
    blockRate BUDGET_SIGN ^ (widthBlocks (widthIndex w) + 1250000) ≤
      zWidth w * (priceQ 1250000 : ℝ) := by
  rw [pow_add]
  have h1 : blockRate BUDGET_SIGN ^ widthBlocks (widthIndex w) ≤ zWidth w := by
    unfold zWidth
    exact blockRate_pow_le_priceQ (by cases w <;> decide)
  have h2 : blockRate BUDGET_SIGN ^ 1250000 ≤ (priceQ 1250000 : ℝ) :=
    blockRate_pow_le_priceQ (by decide)
  have hR0 : 0 ≤ blockRate BUDGET_SIGN := zero_le_one.trans (blockRate_one _)
  exact mul_le_mul h1 h2 (pow_nonneg hR0 _) ((pow_nonneg hR0 _).trans h1)

theorem ht0_hard_pow_le : blockRate BUDGET_SIGN ^ 1870411 ≤ (hardPrice 1 : ℝ) :=
  blockRate_pow_le_priceQ (by decide)

theorem ht1_hard_pow_le : blockRate BUDGET_SIGN ^ 2210765 ≤ (hardPrice 2 : ℝ) :=
  blockRate_pow_le_priceQ (by decide)

theorem ht2_hard_pow_le : blockRate BUDGET_SIGN ^ 2100739 ≤ (hardPrice 3 : ℝ) :=
  blockRate_pow_le_priceQ (by decide)

/-- Generic stage fiber decomposition into `succ` (split by `Good` / `¬ Good` via
`stage_split_good_bad`) and `¬ succ` (bounded by `hardBound * failCap`). -/
theorem stage_succ_fail_split {X : Type} [Fintype X]
    (E succ Good : X → Prop) (cost : X → ℕ)
    (Y_succ Y_fail ordBound hardBound badCap failCap : ℝ)
    (hYs0 : 0 ≤ Y_succ) (hYf0 : 0 ≤ Y_fail) (hhard0 : 0 ≤ hardBound)
    (hord : (𝔼 x : X, if E x ∧ succ x ∧ Good x then blockRate BUDGET_SIGN ^ cost x else 0) ≤
      ordBound * (𝔼 x : X, if E x then (1 : ℝ) else 0))
    (hhard_pt : ∀ x, E x → blockRate BUDGET_SIGN ^ cost x ≤ hardBound)
    (hbad_mass : (𝔼 x : X, if E x ∧ succ x ∧ ¬ Good x then (1 : ℝ) else 0) ≤
      badCap * (𝔼 x : X, if E x then (1 : ℝ) else 0))
    (hfail_mass : (𝔼 x : X, if E x ∧ ¬ succ x then (1 : ℝ) else 0) ≤
      failCap * (𝔼 x : X, if E x then (1 : ℝ) else 0)) :
    (𝔼 x : X, if E x then
      blockRate BUDGET_SIGN ^ cost x * (if succ x then Y_succ else Y_fail) else 0) ≤
    ((ordBound + hardBound * badCap) * Y_succ + (hardBound * failCap) * Y_fail) *
      (𝔼 x : X, if E x then (1 : ℝ) else 0) := by
  have hsplit :
      (𝔼 x : X, if E x then
        blockRate BUDGET_SIGN ^ cost x * (if succ x then Y_succ else Y_fail) else 0) =
      Y_succ * (𝔼 x : X, if E x ∧ succ x then blockRate BUDGET_SIGN ^ cost x else 0) +
      Y_fail * (𝔼 x : X, if E x ∧ ¬ succ x then blockRate BUDGET_SIGN ^ cost x else 0) := by
    rw [Finset.mul_expect, Finset.mul_expect, ← Finset.expect_add_distrib]
    refine Finset.expect_congr rfl fun x _ => ?_
    by_cases hE : E x <;> by_cases hs : succ x <;> simp [hE, hs, mul_comm]
  have hsucc :
      (𝔼 x : X, if E x ∧ succ x then blockRate BUDGET_SIGN ^ cost x else 0) ≤
      (ordBound + hardBound * badCap) * (𝔼 x : X, if E x then (1 : ℝ) else 0) := by
    have hsplit2 :
        (𝔼 x : X, if E x ∧ succ x then blockRate BUDGET_SIGN ^ cost x else 0) =
        (𝔼 x : X, if E x ∧ succ x ∧ Good x then blockRate BUDGET_SIGN ^ cost x else 0) +
        (𝔼 x : X, if E x ∧ succ x ∧ ¬ Good x then blockRate BUDGET_SIGN ^ cost x else 0) := by
      rw [← Finset.expect_add_distrib]
      refine Finset.expect_congr rfl fun x _ => ?_
      by_cases hE : E x <;> by_cases hs : succ x <;> by_cases hG : Good x <;> simp [hE, hs, hG]
    have hbad :
        (𝔼 x : X, if E x ∧ succ x ∧ ¬ Good x then blockRate BUDGET_SIGN ^ cost x else 0) ≤
        hardBound * (𝔼 x : X, if E x ∧ succ x ∧ ¬ Good x then (1 : ℝ) else 0) := by
      rw [Finset.mul_expect]
      refine Finset.expect_le_expect fun x _ => ?_
      by_cases h : E x ∧ succ x ∧ ¬ Good x
      · simp only [if_pos h, mul_one]
        exact hhard_pt x h.1
      · simp only [if_neg h, mul_zero, le_rfl]
    rw [hsplit2, add_mul, mul_assoc]
    exact add_le_add hord (hbad.trans (mul_le_mul_of_nonneg_left hbad_mass hhard0))
  have hfail :
      (𝔼 x : X, if E x ∧ ¬ succ x then blockRate BUDGET_SIGN ^ cost x else 0) ≤
      (hardBound * failCap) * (𝔼 x : X, if E x then (1 : ℝ) else 0) := by
    have hf1 :
        (𝔼 x : X, if E x ∧ ¬ succ x then blockRate BUDGET_SIGN ^ cost x else 0) ≤
        hardBound * (𝔼 x : X, if E x ∧ ¬ succ x then (1 : ℝ) else 0) := by
      rw [Finset.mul_expect]
      refine Finset.expect_le_expect fun x _ => ?_
      by_cases h : E x ∧ ¬ succ x
      · simp only [if_pos h, mul_one]
        exact hhard_pt x h.1
      · simp only [if_neg h, mul_zero, le_rfl]
    rw [mul_assoc]
    exact hf1.trans (mul_le_mul_of_nonneg_left hfail_mass hhard0)
  rw [hsplit]
  have h1 := mul_le_mul_of_nonneg_left hsucc hYs0
  have h2 := mul_le_mul_of_nonneg_left hfail hYf0
  linarith

theorem stage_joint_succ_fail_split {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y]
    (E succ : X → Prop) (Good : X × Y → Prop) (cost : X → ℕ)
    (Y_succ Y_fail ordBound hardBound badCap failCap : ℝ)
    (hYs0 : 0 ≤ Y_succ) (hYf0 : 0 ≤ Y_fail) (hhard0 : 0 ≤ hardBound)
    (hord : (𝔼 p : X × Y, if E p.1 ∧ succ p.1 ∧ Good p then
      blockRate BUDGET_SIGN ^ cost p.1 else 0) ≤
        ordBound * (𝔼 x : X, if E x then (1 : ℝ) else 0))
    (hhard : ∀ x, E x → blockRate BUDGET_SIGN ^ cost x ≤ hardBound)
    (hbad : (𝔼 p : X × Y, if E p.1 ∧ succ p.1 ∧ ¬ Good p then (1 : ℝ) else 0) ≤
      badCap * (𝔼 x : X, if E x then (1 : ℝ) else 0))
    (hfail : (𝔼 p : X × Y, if E p.1 ∧ ¬ succ p.1 then (1 : ℝ) else 0) ≤
      failCap * (𝔼 x : X, if E x then (1 : ℝ) else 0)) :
    (𝔼 x : X, if E x then
      blockRate BUDGET_SIGN ^ cost x * (if succ x then Y_succ else Y_fail) else 0) ≤
    ((ordBound + hardBound * badCap) * Y_succ + (hardBound * failCap) * Y_fail) *
      (𝔼 x : X, if E x then (1 : ℝ) else 0) := by
  have event : (𝔼 p : X × Y, if E p.1 then (1 : ℝ) else 0) =
      𝔼 x : X, if E x then (1 : ℝ) else 0 :=
    ex_fst (fun x : X => if E x then (1 : ℝ) else 0)
  have split := stage_succ_fail_split (fun p : X × Y => E p.1)
    (fun p : X × Y => succ p.1) Good (fun p : X × Y => cost p.1)
    Y_succ Y_fail ordBound hardBound badCap failCap hYs0 hYf0 hhard0
    (by simpa only [event] using hord) (fun p => hhard p.1)
    (by simpa only [event] using hbad) (by simpa only [event] using hfail)
  rw [event, ex_fst] at split
  exact split

private theorem nextVal_nonneg (j : Level) : (0 : ℝ) ≤ (nextValAt quotes15 j : ℝ) := by
  have hq : ∀ l : Fin 15, (0 : ℚ) ≤ nextValAt quotes15 l := by decide +kernel
  exact_mod_cast hq j

private theorem priceQ154_nonneg : (0 : ℝ) ≤ (priceQ 154 : ℝ) := by
  have hq : (0 : ℚ) ≤ priceQ 154 := by decide +kernel
  exact_mod_cast hq

private theorem y0AtWidth_nonneg (j : Level) (w : Width) : (0 : ℝ) ≤ (y0AtWidthQ j w : ℝ) := by
  have hq : ∀ l : Fin 15, ∀ u : Fin 3,
      (0 : ℚ) ≤ (priceQ (widthBlocks u) * ownerCoeffA0Q) * priceQ 154 +
        (priceQ (widthBlocks u) * ownerCoeffF0Q) * nextValAt quotes15 l := by decide +kernel
  unfold y0AtWidthQ ownerA0AtQ ownerF0AtQ
  exact_mod_cast hq j (widthIndex w)

private theorem y1AtWidth_nonneg (j : Level) (w : Width) : (0 : ℝ) ≤ (y1AtWidthQ j w : ℝ) := by
  have h0 := y0AtWidth_nonneg j w
  have hv := nextVal_nonneg j
  have ha : (0 : ℝ) ≤ (stageA 1 : ℝ) := by
    have : (0 : ℚ) ≤ stageA 1 := by decide +kernel
    exact_mod_cast this
  have hf : (0 : ℝ) ≤ (stageF 1 : ℝ) := by
    have : (0 : ℚ) ≤ stageF 1 := by decide +kernel
    exact_mod_cast this
  unfold y1AtWidthQ
  push_cast
  positivity

private theorem y2AtWidth_nonneg (j : Level) (w : Width) : (0 : ℝ) ≤ (y2AtWidthQ j w : ℝ) := by
  have h1 := y1AtWidth_nonneg j w
  have hv := nextVal_nonneg j
  have ha : (0 : ℝ) ≤ (stageA 2 : ℝ) := by
    have : (0 : ℚ) ≤ stageA 2 := by decide +kernel
    exact_mod_cast this
  have hf : (0 : ℝ) ≤ (stageF 2 : ℝ) := by
    have : (0 : ℚ) ≤ stageF 2 := by decide +kernel
    exact_mod_cast this
  unfold y2AtWidthQ
  push_cast
  positivity

def stageJointOrdinaryPrice (stage : Fin 4) (w : Width) : ℝ :=
  (if stage = 0 then zWidth w else (ordinaryPrice stage : ℝ)) *
    ((Uniform2752.CountScreen.data stage.val).multiplier : ℝ) / 10 ^ 10

def stageJointHardPrice (stage : Fin 4) (w : Width) : ℝ :=
  if stage = 0 then zWidth w * (priceQ 1250000 : ℝ) else (hardPrice stage : ℝ)

def stageJointFailCap (stage : Fin 4) : ℝ :=
  if stage.val < 2 then (stageFailQ stage : ℝ) else ((stageBadQ stage + stageVetoQ stage : ℚ) : ℝ)

def stageSuccessQuote (stage : Fin 4) (j : Level) (w : Width) : ℝ :=
  match stage.val with
  | 0 => priceQ 154
  | 1 => y0AtWidthQ j w
  | 2 => y1AtWidthQ j w
  | _ => y2AtWidthQ j w

def stageOutputQuote (stage : Fin 4) (j : Level) (w : Width) : ℝ :=
  match stage.val with
  | 0 => y0AtWidthQ j w
  | 1 => y1AtWidthQ j w
  | 2 => y2AtWidthQ j w
  | _ => y3AtWidthQ j w

theorem stage_joint_quote_coeff (stage : Fin 4) (j : Level) (w : Width) :
    ((stageJointOrdinaryPrice stage w + stageJointHardPrice stage w * (stageBadQ stage : ℝ)) *
      stageSuccessQuote stage j w + stageJointHardPrice stage w * stageJointFailCap stage *
        (nextValAt quotes15 j : ℝ)) = stageOutputQuote stage j w := by
  fin_cases stage
  · change
      ((zWidth w * ((Uniform2752.CountScreen.data 0).multiplier : ℝ) / 10 ^ 10 +
        zWidth w * (priceQ 1250000 : ℝ) * (stageBadQ 0 : ℝ)) * (priceQ 154 : ℝ) +
       (zWidth w * (priceQ 1250000 : ℝ) * (stageFailQ 0 : ℝ)) * (nextValAt quotes15 j : ℝ)) =
      (y0AtWidthQ j w : ℝ)
    unfold y0AtWidthQ ownerA0AtQ ownerF0AtQ ownerCoeffA0Q ownerCoeffF0Q zWidth
    push_cast
    ring
  · change
      (((ordinaryPrice 1 : ℝ) * ((Uniform2752.CountScreen.data 1).multiplier : ℝ) / 10 ^ 10 +
        (hardPrice 1 : ℝ) * (stageBadQ 1 : ℝ)) * (y0AtWidthQ j w : ℝ) +
       ((hardPrice 1 : ℝ) * (stageFailQ 1 : ℝ)) * (nextValAt quotes15 j : ℝ)) =
      (y1AtWidthQ j w : ℝ)
    unfold y1AtWidthQ stageA stageF
    simp only [Fin.val_one, Nat.one_lt_ofNat, ↓reduceIte]
    push_cast
    ring
  · change
      (((ordinaryPrice 2 : ℝ) * ((Uniform2752.CountScreen.data 2).multiplier : ℝ) / 10 ^ 10 +
        (hardPrice 2 : ℝ) * (stageBadQ 2 : ℝ)) * (y1AtWidthQ j w : ℝ) +
       ((hardPrice 2 : ℝ) * ((stageBadQ 2 + stageVetoQ 2 : ℚ) : ℝ)) * (nextValAt quotes15 j : ℝ)) =
      (y2AtWidthQ j w : ℝ)
    unfold y2AtWidthQ stageA stageF
    simp only [show ¬ ((2 : Fin 4).val < 2) by decide, ↓reduceIte]
    push_cast
    ring
  · change
      (((ordinaryPrice 3 : ℝ) * ((Uniform2752.CountScreen.data 3).multiplier : ℝ) / 10 ^ 10 +
        (hardPrice 3 : ℝ) * (stageBadQ 3 : ℝ)) * (y2AtWidthQ j w : ℝ) +
       ((hardPrice 3 : ℝ) * ((stageBadQ 3 + stageVetoQ 3 : ℚ) : ℝ)) * (nextValAt quotes15 j : ℝ)) =
      (y3AtWidthQ j w : ℝ)
    unfold y3AtWidthQ stageA stageF
    simp only [show ¬ ((3 : Fin 4).val < 2) by decide, ↓reduceIte]
    push_cast
    ring

private theorem stage_success_quote_nonneg (stage : Fin 4) (j : Level) (w : Width) :
    0 ≤ stageSuccessQuote stage j w := by
  fin_cases stage
  · exact priceQ154_nonneg
  · exact y0AtWidth_nonneg j w
  · exact y1AtWidth_nonneg j w
  · exact y2AtWidth_nonneg j w

private theorem stage_joint_hard_nonneg (stage : Fin 4) (w : Width) :
    0 ≤ stageJointHardPrice stage w := by
  have rate : 0 ≤ blockRate BUDGET_SIGN := zero_le_one.trans (blockRate_one _)
  fin_cases stage
  · exact (pow_nonneg rate _).trans (owner_hard_pow_le w)
  · exact (pow_nonneg rate _).trans ht0_hard_pow_le
  · exact (pow_nonneg rate _).trans ht1_hard_pow_le
  · exact (pow_nonneg rate _).trans ht2_hard_pow_le

/-- Apply the exact sheet quote to the good, bad and failure moments on the joint sample. -/
theorem stage_joint_price {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y]
    (stage : Fin 4) (j : Level) (w : Width)
    (E succ : X → Prop) (Good : X × Y → Prop) (cost : X → ℕ)
    (hord : (𝔼 p : X × Y, if E p.1 ∧ succ p.1 ∧ Good p then
      blockRate BUDGET_SIGN ^ cost p.1 else 0) ≤
        stageJointOrdinaryPrice stage w * (𝔼 x : X, if E x then (1 : ℝ) else 0))
    (hhard : ∀ x, E x → blockRate BUDGET_SIGN ^ cost x ≤ stageJointHardPrice stage w)
    (hbad : (𝔼 p : X × Y, if E p.1 ∧ succ p.1 ∧ ¬ Good p then (1 : ℝ) else 0) ≤
      (stageBadQ stage : ℝ) * (𝔼 x : X, if E x then (1 : ℝ) else 0))
    (hfail : (𝔼 p : X × Y, if E p.1 ∧ ¬ succ p.1 then (1 : ℝ) else 0) ≤
      stageJointFailCap stage * (𝔼 x : X, if E x then (1 : ℝ) else 0)) :
    (𝔼 x : X, if E x then
      blockRate BUDGET_SIGN ^ cost x *
        (if succ x then stageSuccessQuote stage j w else (nextValAt quotes15 j : ℝ))
      else 0) ≤ stageOutputQuote stage j w * (𝔼 x : X, if E x then (1 : ℝ) else 0) := by
  have bound := stage_joint_succ_fail_split E succ Good cost
    (stageSuccessQuote stage j w) (nextValAt quotes15 j : ℝ)
    (stageJointOrdinaryPrice stage w) (stageJointHardPrice stage w)
    (stageBadQ stage : ℝ) (stageJointFailCap stage)
    (stage_success_quote_nonneg stage j w) (nextVal_nonneg j) (stage_joint_hard_nonneg stage w)
    hord hhard hbad hfail
  rw [stage_joint_quote_coeff] at bound
  exact bound

variable {D : Finset Query}
variable (s : Submission) (sk : SecretKey) (tree : Sample D → MachineState)
  (mark : Sample D → Mark)

/-! ## 2. `CERT.3.2.6.1` — Owner fiber bound (`hstage0_of_coupling`) -/

/-- Proves `hstage0` on a concrete `τHT0` fiber `d₀` using `owner_ideal_bound w` (exact uniform
power-of-two residues `b = 1`), the whole-cache hard owner bound `widthBlocks + 1250000`, and
the `stageBadQ 0` / `stageFailQ 0` defect mass bounds. -/
theorem hstage0_of_coupling {α : Type} (top : OracleComp HashSpec α) (m : Message) {i : ℕ} {j : Level}
    (c : Tr D) (w : Width) (st : StageTimes D)
    (succ3 succ2 succ1 succ0 Good0 : (D → BitVec 256) → Prop)
    (d₀ : Fin (CYCLE_LIMIT + 1) × Fin (CYCLE_LIMIT + 1) × Fin (CYCLE_LIMIT + 1) ×
      Fin (CYCLE_LIMIT + 1) × Tr D × Tr D × Tr D × Tr D)
    (hcouple :
      let E₀' := fun g => τHT0 s sk m st g = d₀ ∧
        transcript s sk tree mark top i (m, g) = c ∧
        liveAt s sk tree mark i (m, g) = some j ∧
        kindAt s sk tree mark i (m, g) = .fresh ∧
        widthAt s sk tree mark i (m, g) = w ∧ succ3 g ∧ succ2 g ∧ succ1 g
      ∃ (N V : Type) (_ : Fintype N) (_ : DecidableEq N) (_ : Fintype V) (_ : DecidableEq V)
        (_ : Nonempty V) (π : V → N) (res : ∀ b, N → Fin (2 ^ b)) (acc : V → Bool),
        (∀ b ≤ 9, Bal fun v => res b (π v)) ∧
        (𝔼 v, if acc v then (1 : ℝ) else 0) =
          ((Uniform2754.Alt131.KH * Uniform2752.StrictGate.NSs : ℕ) : ℝ) / Tt ∧
        (𝔼 g : D → BitVec 256, if E₀' g ∧ succ0 g ∧ Good0 g
          then blockRate BUDGET_SIGN ^ costOwn s sk m st g else 0) ≤
        (blockRate BUDGET_SIGN ^ (ownerFixedBlocks w + 97) *
          Weighted.offered π res Uniform2754.Owner.ftsWeight acc
            (blockRate BUDGET_SIGN) (Uniform2754.Calls.shape w)
            (Uniform2754.Calls.limits w).length) *
          (𝔼 g : D → BitVec 256, if E₀' g then (1 : ℝ) else 0))
    (hhard : ∀ g, τHT0 s sk m st g = d₀ →
      transcript s sk tree mark top i (m, g) = c →
      liveAt s sk tree mark i (m, g) = some j →
      kindAt s sk tree mark i (m, g) = .fresh →
      widthAt s sk tree mark i (m, g) = w →
      succ3 g → succ2 g → succ1 g →
      costOwn s sk m st g ≤ widthBlocks (widthIndex w) + 1250000)
    (hbad :
      let E₀' := fun g => τHT0 s sk m st g = d₀ ∧
        transcript s sk tree mark top i (m, g) = c ∧
        liveAt s sk tree mark i (m, g) = some j ∧
        kindAt s sk tree mark i (m, g) = .fresh ∧
        widthAt s sk tree mark i (m, g) = w ∧ succ3 g ∧ succ2 g ∧ succ1 g
      (𝔼 g : D → BitVec 256, if E₀' g ∧ succ0 g ∧ ¬ Good0 g then (1 : ℝ) else 0) ≤
      (stageBadQ 0 : ℝ) * (𝔼 g : D → BitVec 256, if E₀' g then (1 : ℝ) else 0))
    (hfail :
      let E₀' := fun g => τHT0 s sk m st g = d₀ ∧
        transcript s sk tree mark top i (m, g) = c ∧
        liveAt s sk tree mark i (m, g) = some j ∧
        kindAt s sk tree mark i (m, g) = .fresh ∧
        widthAt s sk tree mark i (m, g) = w ∧ succ3 g ∧ succ2 g ∧ succ1 g
      (𝔼 g : D → BitVec 256, if E₀' g ∧ ¬ succ0 g then (1 : ℝ) else 0) ≤
      (stageFailQ 0 : ℝ) * (𝔼 g : D → BitVec 256, if E₀' g then (1 : ℝ) else 0)) :
    let R := blockRate BUDGET_SIGN
    let E₀ := fun g => transcript s sk tree mark top i (m, g) = c ∧
      liveAt s sk tree mark i (m, g) = some j ∧
      kindAt s sk tree mark i (m, g) = .fresh ∧
      widthAt s sk tree mark i (m, g) = w ∧ succ3 g ∧ succ2 g ∧ succ1 g
    (𝔼 g : D → BitVec 256, if τHT0 s sk m st g = d₀ then
      (if E₀ g then
        R ^ costOwn s sk m st g *
          (if succ0 g then (priceQ 154 : ℝ) else (nextValAt quotes15 j : ℝ))
       else 0) else 0) ≤
    (y0AtWidthQ j w : ℝ) *
      (𝔼 g : D → BitVec 256, if τHT0 s sk m st g = d₀ then
        (if E₀ g then (1 : ℝ) else 0) else 0) := by
  dsimp only
  let E₀' := fun g : D → BitVec 256 => τHT0 s sk m st g = d₀ ∧
    transcript s sk tree mark top i (m, g) = c ∧
    liveAt s sk tree mark i (m, g) = some j ∧
    kindAt s sk tree mark i (m, g) = .fresh ∧
    widthAt s sk tree mark i (m, g) = w ∧ succ3 g ∧ succ2 g ∧ succ1 g
  obtain ⟨N, V, _, _, _, _, _, π, res, acc, hbal, hx, hord_raw⟩ := hcouple
  have hprob0 : 0 ≤ 𝔼 g : D → BitVec 256, if E₀' g then (1 : ℝ) else 0 :=
    Finset.expect_nonneg fun _ _ => by split_ifs <;> norm_num
  have hord : (𝔼 g : D → BitVec 256, if E₀' g ∧ succ0 g ∧ Good0 g
      then blockRate BUDGET_SIGN ^ costOwn s sk m st g else 0) ≤
      (zWidth w * ((Uniform2752.CountScreen.data 0).multiplier : ℝ) / 10 ^ 10) *
        (𝔼 g : D → BitVec 256, if E₀' g then (1 : ℝ) else 0) :=
    hord_raw.trans (mul_le_mul_of_nonneg_right (owner_ideal_bound w π res acc hbal hx) hprob0)
  have hhard0 : 0 ≤ zWidth w * (priceQ 1250000 : ℝ) :=
    (pow_nonneg (zero_le_one.trans (blockRate_one _)) _).trans (owner_hard_pow_le w)
  have hhard_pt : ∀ g, E₀' g →
      blockRate BUDGET_SIGN ^ costOwn s sk m st g ≤ zWidth w * (priceQ 1250000 : ℝ) := by
    intro g hg
    have hc := hhard g hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1 hg.2.2.2.2.1
      hg.2.2.2.2.2.1 hg.2.2.2.2.2.2.1 hg.2.2.2.2.2.2.2
    exact (pow_le_pow_right₀ (blockRate_one _) hc).trans (owner_hard_pow_le w)
  have hmain := stage_succ_fail_split E₀' succ0 Good0 (costOwn s sk m st)
    (priceQ 154 : ℝ) (nextValAt quotes15 j : ℝ)
    (zWidth w * ((Uniform2752.CountScreen.data 0).multiplier : ℝ) / 10 ^ 10)
    (zWidth w * (priceQ 1250000 : ℝ)) (stageBadQ 0 : ℝ) (stageFailQ 0 : ℝ)
    priceQ154_nonneg (nextVal_nonneg j) hhard0 hord hhard_pt hbad hfail
  have hcoeff :
      ((zWidth w * ((Uniform2752.CountScreen.data 0).multiplier : ℝ) / 10 ^ 10 +
        zWidth w * (priceQ 1250000 : ℝ) * (stageBadQ 0 : ℝ)) * (priceQ 154 : ℝ) +
       (zWidth w * (priceQ 1250000 : ℝ) * (stageFailQ 0 : ℝ)) * (nextValAt quotes15 j : ℝ)) =
      (y0AtWidthQ j w : ℝ) := stage_joint_quote_coeff (0 : Fin 4) j w
  rw [hcoeff] at hmain
  have heqL :
      (𝔼 g : D → BitVec 256, if τHT0 s sk m st g = d₀ then
        (if transcript s sk tree mark top i (m, g) = c ∧
            liveAt s sk tree mark i (m, g) = some j ∧
            kindAt s sk tree mark i (m, g) = .fresh ∧
            widthAt s sk tree mark i (m, g) = w ∧ succ3 g ∧ succ2 g ∧ succ1 g then
          blockRate BUDGET_SIGN ^ costOwn s sk m st g *
            (if succ0 g then (priceQ 154 : ℝ) else (nextValAt quotes15 j : ℝ))
         else 0) else 0) =
      (𝔼 g : D → BitVec 256, if E₀' g then
        blockRate BUDGET_SIGN ^ costOwn s sk m st g *
          (if succ0 g then (priceQ 154 : ℝ) else (nextValAt quotes15 j : ℝ)) else 0) :=
    Finset.expect_congr rfl fun g _ => by by_cases h1 : τHT0 s sk m st g = d₀ <;> simp [E₀', h1]
  have heqR :
      (𝔼 g : D → BitVec 256, if τHT0 s sk m st g = d₀ then
        (if transcript s sk tree mark top i (m, g) = c ∧
            liveAt s sk tree mark i (m, g) = some j ∧
            kindAt s sk tree mark i (m, g) = .fresh ∧
            widthAt s sk tree mark i (m, g) = w ∧ succ3 g ∧ succ2 g ∧ succ1 g then
          (1 : ℝ) else 0) else 0) =
      (𝔼 g : D → BitVec 256, if E₀' g then (1 : ℝ) else 0) :=
    Finset.expect_congr rfl fun g _ => by by_cases h1 : τHT0 s sk m st g = d₀ <;> simp [E₀', h1]
  rw [heqL, heqR]
  exact hmain

/-! ## 3. `CERT.3.2.6.2` — HT0 fiber bound (`hstage1_of_coupling`) -/

/-- Proves `hstage1` on a concrete `τHT1` fiber `d₁` using `ht0_salt_step_density_bound`
(absorbing residue density `b ≤ htResidueDensity` into `(2^40 + 1) / S`), hard bound `1870411`,
and `stageBadQ 1` / `stageFailQ 1` defect masses. -/
theorem hstage1_of_coupling {α : Type} (top : OracleComp HashSpec α) (m : Message) {i : ℕ} {j : Level}
    (c : Tr D) (w : Width) (st : StageTimes D)
    (succ3 succ2 succ1 Good1 : (D → BitVec 256) → Prop)
    (d₁ : Fin (CYCLE_LIMIT + 1) × Fin (CYCLE_LIMIT + 1) × Fin (CYCLE_LIMIT + 1) ×
      Tr D × Tr D × Tr D)
    (b : ℝ) (hb0 : 0 ≤ b) (hb : b ≤ htResidueDensity)
    (hcouple :
      let E₁' := fun g => τHT1 s sk m st g = d₁ ∧
        transcript s sk tree mark top i (m, g) = c ∧
        liveAt s sk tree mark i (m, g) = some j ∧
        kindAt s sk tree mark i (m, g) = .fresh ∧
        widthAt s sk tree mark i (m, g) = w ∧ succ3 g ∧ succ2 g
      (𝔼 g : D → BitVec 256, if E₁' g ∧ succ1 g ∧ Good1 g
        then blockRate BUDGET_SIGN ^ costHT0 s sk m st g else 0) ≤
      (b * (blockRate BUDGET_SIGN ^ 570411 *
        geo ((Low2752T0.J.B : ℝ) / Tt) 898520 (fun t => blockRate BUDGET_SIGN ^ t *
          Uniform2752.Salt.step (blockRate BUDGET_SIGN) (Low2752T0.J.b + 1) Low2752T0.J.C
            (ordinate Low2752T0.c8.table) (ordinate Low2752T0.c8.table) t))) *
        (𝔼 g : D → BitVec 256, if E₁' g then (1 : ℝ) else 0))
    (hhard : ∀ g, τHT1 s sk m st g = d₁ →
      transcript s sk tree mark top i (m, g) = c →
      liveAt s sk tree mark i (m, g) = some j →
      kindAt s sk tree mark i (m, g) = .fresh →
      widthAt s sk tree mark i (m, g) = w →
      succ3 g → succ2 g → costHT0 s sk m st g ≤ 1870411)
    (hbad :
      let E₁' := fun g => τHT1 s sk m st g = d₁ ∧
        transcript s sk tree mark top i (m, g) = c ∧
        liveAt s sk tree mark i (m, g) = some j ∧
        kindAt s sk tree mark i (m, g) = .fresh ∧
        widthAt s sk tree mark i (m, g) = w ∧ succ3 g ∧ succ2 g
      (𝔼 g : D → BitVec 256, if E₁' g ∧ succ1 g ∧ ¬ Good1 g then (1 : ℝ) else 0) ≤
      (stageBadQ 1 : ℝ) * (𝔼 g : D → BitVec 256, if E₁' g then (1 : ℝ) else 0))
    (hfail :
      let E₁' := fun g => τHT1 s sk m st g = d₁ ∧
        transcript s sk tree mark top i (m, g) = c ∧
        liveAt s sk tree mark i (m, g) = some j ∧
        kindAt s sk tree mark i (m, g) = .fresh ∧
        widthAt s sk tree mark i (m, g) = w ∧ succ3 g ∧ succ2 g
      (𝔼 g : D → BitVec 256, if E₁' g ∧ ¬ succ1 g then (1 : ℝ) else 0) ≤
      (stageFailQ 1 : ℝ) * (𝔼 g : D → BitVec 256, if E₁' g then (1 : ℝ) else 0)) :
    let R := blockRate BUDGET_SIGN
    let E₁ := fun g => transcript s sk tree mark top i (m, g) = c ∧
      liveAt s sk tree mark i (m, g) = some j ∧
      kindAt s sk tree mark i (m, g) = .fresh ∧
      widthAt s sk tree mark i (m, g) = w ∧ succ3 g ∧ succ2 g
    (𝔼 g : D → BitVec 256, if τHT1 s sk m st g = d₁ then
      (if E₁ g then
        R ^ costHT0 s sk m st g *
          (if succ1 g then (y0AtWidthQ j w : ℝ) else (nextValAt quotes15 j : ℝ))
       else 0) else 0) ≤
    (y1AtWidthQ j w : ℝ) *
      (𝔼 g : D → BitVec 256, if τHT1 s sk m st g = d₁ then
        (if E₁ g then (1 : ℝ) else 0) else 0) := by
  dsimp only
  let E₁' := fun g : D → BitVec 256 => τHT1 s sk m st g = d₁ ∧
    transcript s sk tree mark top i (m, g) = c ∧
    liveAt s sk tree mark i (m, g) = some j ∧
    kindAt s sk tree mark i (m, g) = .fresh ∧
    widthAt s sk tree mark i (m, g) = w ∧ succ3 g ∧ succ2 g
  have hprob0 : 0 ≤ 𝔼 g : D → BitVec 256, if E₁' g then (1 : ℝ) else 0 :=
    Finset.expect_nonneg fun _ _ => by split_ifs <;> norm_num
  have hord := hcouple.trans
    (mul_le_mul_of_nonneg_right (ht0_salt_step_density_bound 898520 b hb0 hb) hprob0)
  have hhard0 : 0 ≤ (hardPrice 1 : ℝ) :=
    (pow_nonneg (zero_le_one.trans (blockRate_one _)) _).trans ht0_hard_pow_le
  have hhard_pt : ∀ g, E₁' g → blockRate BUDGET_SIGN ^ costHT0 s sk m st g ≤ (hardPrice 1 : ℝ) := by
    intro g hg
    exact (pow_le_pow_right₀ (blockRate_one _)
      (hhard g hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1 hg.2.2.2.2.1 hg.2.2.2.2.2.1 hg.2.2.2.2.2.2)).trans
      ht0_hard_pow_le
  have hmain := stage_succ_fail_split E₁' succ1 Good1 (costHT0 s sk m st)
    (y0AtWidthQ j w : ℝ) (nextValAt quotes15 j : ℝ)
    ((ordinaryPrice 1 : ℝ) * ((Uniform2752.CountScreen.data 1).multiplier : ℝ) / 10 ^ 10)
    (hardPrice 1 : ℝ) (stageBadQ 1 : ℝ) (stageFailQ 1 : ℝ)
    (y0AtWidth_nonneg j w) (nextVal_nonneg j) hhard0 hord hhard_pt hbad hfail
  have hcoeff :
      (((ordinaryPrice 1 : ℝ) * ((Uniform2752.CountScreen.data 1).multiplier : ℝ) / 10 ^ 10 +
        (hardPrice 1 : ℝ) * (stageBadQ 1 : ℝ)) * (y0AtWidthQ j w : ℝ) +
       ((hardPrice 1 : ℝ) * (stageFailQ 1 : ℝ)) * (nextValAt quotes15 j : ℝ)) =
      (y1AtWidthQ j w : ℝ) := stage_joint_quote_coeff (1 : Fin 4) j w
  rw [hcoeff] at hmain
  have heqL :
      (𝔼 g : D → BitVec 256, if τHT1 s sk m st g = d₁ then
        (if transcript s sk tree mark top i (m, g) = c ∧
            liveAt s sk tree mark i (m, g) = some j ∧
            kindAt s sk tree mark i (m, g) = .fresh ∧
            widthAt s sk tree mark i (m, g) = w ∧ succ3 g ∧ succ2 g then
          blockRate BUDGET_SIGN ^ costHT0 s sk m st g *
            (if succ1 g then (y0AtWidthQ j w : ℝ) else (nextValAt quotes15 j : ℝ))
         else 0) else 0) =
      (𝔼 g : D → BitVec 256, if E₁' g then
        blockRate BUDGET_SIGN ^ costHT0 s sk m st g *
          (if succ1 g then (y0AtWidthQ j w : ℝ) else (nextValAt quotes15 j : ℝ)) else 0) :=
    Finset.expect_congr rfl fun g _ => by by_cases h1 : τHT1 s sk m st g = d₁ <;> simp [E₁', h1]
  have heqR :
      (𝔼 g : D → BitVec 256, if τHT1 s sk m st g = d₁ then
        (if transcript s sk tree mark top i (m, g) = c ∧
            liveAt s sk tree mark i (m, g) = some j ∧
            kindAt s sk tree mark i (m, g) = .fresh ∧
            widthAt s sk tree mark i (m, g) = w ∧ succ3 g ∧ succ2 g then
          (1 : ℝ) else 0) else 0) =
      (𝔼 g : D → BitVec 256, if E₁' g then (1 : ℝ) else 0) :=
    Finset.expect_congr rfl fun g _ => by by_cases h1 : τHT1 s sk m st g = d₁ <;> simp [E₁', h1]
  rw [heqL, heqR]
  exact hmain

/-! ## 4. `CERT.3.2.6.3` — HT1 fiber bound (`hstage2_of_coupling`) -/

/-- Proves `hstage2` on a concrete `τHT2` fiber `d₂` using `ht1_salt_step_density_bound`
(absorbing residue density `b ≤ htResidueDensity`), hard bound `2210765`, and `stageBadQ 2` /
`stageBadQ 2 + stageVetoQ 2` defect masses. -/
theorem hstage2_of_coupling {α : Type} (top : OracleComp HashSpec α) (m : Message) {i : ℕ} {j : Level}
    (c : Tr D) (w : Width) (st : StageTimes D)
    (succ3 succ2 Good2 : (D → BitVec 256) → Prop)
    (d₂ : Fin (CYCLE_LIMIT + 1) × Fin (CYCLE_LIMIT + 1) × Tr D × Tr D)
    (b : ℝ) (hb0 : 0 ≤ b) (hb : b ≤ htResidueDensity)
    (hcouple :
      let E₂' := fun g => τHT2 s sk m st g = d₂ ∧
        transcript s sk tree mark top i (m, g) = c ∧
        liveAt s sk tree mark i (m, g) = some j ∧
        kindAt s sk tree mark i (m, g) = .fresh ∧
        widthAt s sk tree mark i (m, g) = w ∧ succ3 g
      (𝔼 g : D → BitVec 256, if E₂' g ∧ succ2 g ∧ Good2 g
        then blockRate BUDGET_SIGN ^ costHT1 s sk m st g else 0) ≤
      (b * (blockRate BUDGET_SIGN ^ 917683 *
        geo ((Low2752T1.J.B : ℝ) / Tt) 1090041 (fun t => blockRate BUDGET_SIGN ^ t *
          Uniform2752.Salt.step (blockRate BUDGET_SIGN) (Low2752T1.J.b + 1) Low2752T1.J.C
            (ordinate Low2752T1.c9.table) (ordinate Low2752T1.c16.table) t))) *
        (𝔼 g : D → BitVec 256, if E₂' g then (1 : ℝ) else 0))
    (hhard : ∀ g, τHT2 s sk m st g = d₂ →
      transcript s sk tree mark top i (m, g) = c →
      liveAt s sk tree mark i (m, g) = some j →
      kindAt s sk tree mark i (m, g) = .fresh →
      widthAt s sk tree mark i (m, g) = w →
      succ3 g → costHT1 s sk m st g ≤ 2210765)
    (hbad :
      let E₂' := fun g => τHT2 s sk m st g = d₂ ∧
        transcript s sk tree mark top i (m, g) = c ∧
        liveAt s sk tree mark i (m, g) = some j ∧
        kindAt s sk tree mark i (m, g) = .fresh ∧
        widthAt s sk tree mark i (m, g) = w ∧ succ3 g
      (𝔼 g : D → BitVec 256, if E₂' g ∧ succ2 g ∧ ¬ Good2 g then (1 : ℝ) else 0) ≤
      (stageBadQ 2 : ℝ) * (𝔼 g : D → BitVec 256, if E₂' g then (1 : ℝ) else 0))
    (hfail :
      let E₂' := fun g => τHT2 s sk m st g = d₂ ∧
        transcript s sk tree mark top i (m, g) = c ∧
        liveAt s sk tree mark i (m, g) = some j ∧
        kindAt s sk tree mark i (m, g) = .fresh ∧
        widthAt s sk tree mark i (m, g) = w ∧ succ3 g
      (𝔼 g : D → BitVec 256, if E₂' g ∧ ¬ succ2 g then (1 : ℝ) else 0) ≤
      ((stageBadQ 2 + stageVetoQ 2 : ℚ) : ℝ) *
        (𝔼 g : D → BitVec 256, if E₂' g then (1 : ℝ) else 0)) :
    let R := blockRate BUDGET_SIGN
    let E₂ := fun g => transcript s sk tree mark top i (m, g) = c ∧
      liveAt s sk tree mark i (m, g) = some j ∧
      kindAt s sk tree mark i (m, g) = .fresh ∧
      widthAt s sk tree mark i (m, g) = w ∧ succ3 g
    (𝔼 g : D → BitVec 256, if τHT2 s sk m st g = d₂ then
      (if E₂ g then
        R ^ costHT1 s sk m st g *
          (if succ2 g then (y1AtWidthQ j w : ℝ) else (nextValAt quotes15 j : ℝ))
       else 0) else 0) ≤
    (y2AtWidthQ j w : ℝ) *
      (𝔼 g : D → BitVec 256, if τHT2 s sk m st g = d₂ then
        (if E₂ g then (1 : ℝ) else 0) else 0) := by
  dsimp only
  let E₂' := fun g : D → BitVec 256 => τHT2 s sk m st g = d₂ ∧
    transcript s sk tree mark top i (m, g) = c ∧
    liveAt s sk tree mark i (m, g) = some j ∧
    kindAt s sk tree mark i (m, g) = .fresh ∧
    widthAt s sk tree mark i (m, g) = w ∧ succ3 g
  have hprob0 : 0 ≤ 𝔼 g : D → BitVec 256, if E₂' g then (1 : ℝ) else 0 :=
    Finset.expect_nonneg fun _ _ => by split_ifs <;> norm_num
  have hord := hcouple.trans
    (mul_le_mul_of_nonneg_right (ht1_salt_step_density_bound 1090041 b hb0 hb) hprob0)
  have hhard0 : 0 ≤ (hardPrice 2 : ℝ) :=
    (pow_nonneg (zero_le_one.trans (blockRate_one _)) _).trans ht1_hard_pow_le
  have hhard_pt : ∀ g, E₂' g → blockRate BUDGET_SIGN ^ costHT1 s sk m st g ≤ (hardPrice 2 : ℝ) := by
    intro g hg
    exact (pow_le_pow_right₀ (blockRate_one _)
      (hhard g hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1 hg.2.2.2.2.1 hg.2.2.2.2.2)).trans ht1_hard_pow_le
  have hmain := stage_succ_fail_split E₂' succ2 Good2 (costHT1 s sk m st)
    (y1AtWidthQ j w : ℝ) (nextValAt quotes15 j : ℝ)
    ((ordinaryPrice 2 : ℝ) * ((Uniform2752.CountScreen.data 2).multiplier : ℝ) / 10 ^ 10)
    (hardPrice 2 : ℝ) (stageBadQ 2 : ℝ) ((stageBadQ 2 + stageVetoQ 2 : ℚ) : ℝ)
    (y1AtWidth_nonneg j w) (nextVal_nonneg j) hhard0 hord hhard_pt hbad hfail
  have hcoeff :
      (((ordinaryPrice 2 : ℝ) * ((Uniform2752.CountScreen.data 2).multiplier : ℝ) / 10 ^ 10 +
        (hardPrice 2 : ℝ) * (stageBadQ 2 : ℝ)) * (y1AtWidthQ j w : ℝ) +
       ((hardPrice 2 : ℝ) * ((stageBadQ 2 + stageVetoQ 2 : ℚ) : ℝ)) * (nextValAt quotes15 j : ℝ)) =
      (y2AtWidthQ j w : ℝ) := stage_joint_quote_coeff (2 : Fin 4) j w
  rw [hcoeff] at hmain
  have heqL :
      (𝔼 g : D → BitVec 256, if τHT2 s sk m st g = d₂ then
        (if transcript s sk tree mark top i (m, g) = c ∧
            liveAt s sk tree mark i (m, g) = some j ∧
            kindAt s sk tree mark i (m, g) = .fresh ∧
            widthAt s sk tree mark i (m, g) = w ∧ succ3 g then
          blockRate BUDGET_SIGN ^ costHT1 s sk m st g *
            (if succ2 g then (y1AtWidthQ j w : ℝ) else (nextValAt quotes15 j : ℝ))
         else 0) else 0) =
      (𝔼 g : D → BitVec 256, if E₂' g then
        blockRate BUDGET_SIGN ^ costHT1 s sk m st g *
          (if succ2 g then (y1AtWidthQ j w : ℝ) else (nextValAt quotes15 j : ℝ)) else 0) :=
    Finset.expect_congr rfl fun g _ => by by_cases h1 : τHT2 s sk m st g = d₂ <;> simp [E₂', h1]
  have heqR :
      (𝔼 g : D → BitVec 256, if τHT2 s sk m st g = d₂ then
        (if transcript s sk tree mark top i (m, g) = c ∧
            liveAt s sk tree mark i (m, g) = some j ∧
            kindAt s sk tree mark i (m, g) = .fresh ∧
            widthAt s sk tree mark i (m, g) = w ∧ succ3 g then
          (1 : ℝ) else 0) else 0) =
      (𝔼 g : D → BitVec 256, if E₂' g then (1 : ℝ) else 0) :=
    Finset.expect_congr rfl fun g _ => by by_cases h1 : τHT2 s sk m st g = d₂ <;> simp [E₂', h1]
  rw [heqL, heqR]
  exact hmain

/-! ## 5. `CERT.3.2.6.4` — HT2 fiber bound (`hstage3_of_coupling`) -/

/-- Proves `hstage3` on the concrete scan fiber `c` using `ht2_salt_step_density_bound`
(absorbing residue density `b ≤ htResidueDensity`), hard bound `2100739`, and `stageBadQ 3` /
`stageBadQ 3 + stageVetoQ 3` defect masses. -/
theorem hstage3_of_coupling {α : Type} (top : OracleComp HashSpec α) (m : Message) {i : ℕ} {j : Level}
    (c : Tr D) (q₀ : D) (mk : Mark) (fs : History Place) (w : Width) (st : StageTimes D)
    (succ3 Good3 : (D → BitVec 256) → Prop)
    (b : ℝ) (hb0 : 0 ≤ b) (hb : b ≤ htResidueDensity)
    (hsub : ∀ g, transcript s sk tree mark top i (m, g) = c →
      liveAt s sk tree mark i (m, g) = some j →
      kindAt s sk tree mark i (m, g) = .fresh →
      widthAt s sk tree mark i (m, g) = w →
      Uniform2752.PhysSelect.kind mk fs (g q₀) = .fresh w)
    (hcouple :
      let E₃ := fun g => transcript s sk tree mark top i (m, g) = c ∧
        liveAt s sk tree mark i (m, g) = some j ∧
        kindAt s sk tree mark i (m, g) = .fresh ∧
        widthAt s sk tree mark i (m, g) = w
      (𝔼 g : D → BitVec 256, if E₃ g ∧ succ3 g ∧ Good3 g
        then blockRate BUDGET_SIGN ^ costHT2 s sk m st g else 0) ≤
      (b * (blockRate BUDGET_SIGN ^ 570411 *
        geo ((Low2752T2.J.B : ℝ) / Tt) 1328199 (fun t => blockRate BUDGET_SIGN ^ t *
          Uniform2752.Salt.step (blockRate BUDGET_SIGN) (Low2752T2.J.b + 1) Low2752T2.J.C
            (ordinate Low2752T2.c8.table) (ordinate Low2752T2.c8.table) t))) *
        (𝔼 g : D → BitVec 256, if E₃ g then (1 : ℝ) else 0))
    (hhard : ∀ g, transcript s sk tree mark top i (m, g) = c →
      liveAt s sk tree mark i (m, g) = some j →
      kindAt s sk tree mark i (m, g) = .fresh →
      widthAt s sk tree mark i (m, g) = w →
      costHT2 s sk m st g ≤ 2100739)
    (hbad :
      let E₃ := fun g => transcript s sk tree mark top i (m, g) = c ∧
        liveAt s sk tree mark i (m, g) = some j ∧
        kindAt s sk tree mark i (m, g) = .fresh ∧
        widthAt s sk tree mark i (m, g) = w
      (𝔼 g : D → BitVec 256, if E₃ g ∧ succ3 g ∧ ¬ Good3 g then (1 : ℝ) else 0) ≤
      (stageBadQ 3 : ℝ) * (𝔼 g : D → BitVec 256, if E₃ g then (1 : ℝ) else 0))
    (hfail :
      let E₃ := fun g => transcript s sk tree mark top i (m, g) = c ∧
        liveAt s sk tree mark i (m, g) = some j ∧
        kindAt s sk tree mark i (m, g) = .fresh ∧
        widthAt s sk tree mark i (m, g) = w
      (𝔼 g : D → BitVec 256, if E₃ g ∧ ¬ succ3 g then (1 : ℝ) else 0) ≤
      ((stageBadQ 3 + stageVetoQ 3 : ℚ) : ℝ) *
        (𝔼 g : D → BitVec 256, if E₃ g then (1 : ℝ) else 0)) :
    let R := blockRate BUDGET_SIGN
    let E₃ := fun g => transcript s sk tree mark top i (m, g) = c ∧
      liveAt s sk tree mark i (m, g) = some j ∧
      kindAt s sk tree mark i (m, g) = .fresh ∧
      widthAt s sk tree mark i (m, g) = w
    (𝔼 g : D → BitVec 256, if E₃ g then
      R ^ costHT2 s sk m st g *
        (if succ3 g then (y2AtWidthQ j w : ℝ) else (nextValAt quotes15 j : ℝ))
     else 0) ≤
    (y3AtWidthQ j w : ℝ) *
      (𝔼 g : D → BitVec 256, if transcript s sk tree mark top i (m, g) = c ∧
        Uniform2752.PhysSelect.kind mk fs (g q₀) = .fresh w then (1 : ℝ) else 0) := by
  dsimp only
  let E₃ := fun g : D → BitVec 256 => transcript s sk tree mark top i (m, g) = c ∧
    liveAt s sk tree mark i (m, g) = some j ∧
    kindAt s sk tree mark i (m, g) = .fresh ∧
    widthAt s sk tree mark i (m, g) = w
  have hprob0 : 0 ≤ 𝔼 g : D → BitVec 256, if E₃ g then (1 : ℝ) else 0 :=
    Finset.expect_nonneg fun _ _ => by split_ifs <;> norm_num
  have hord := hcouple.trans
    (mul_le_mul_of_nonneg_right (ht2_salt_step_density_bound 1328199 b hb0 hb) hprob0)
  have hhard0 : 0 ≤ (hardPrice 3 : ℝ) :=
    (pow_nonneg (zero_le_one.trans (blockRate_one _)) _).trans ht2_hard_pow_le
  have hhard_pt : ∀ g, E₃ g → blockRate BUDGET_SIGN ^ costHT2 s sk m st g ≤ (hardPrice 3 : ℝ) := by
    intro g hg
    exact (pow_le_pow_right₀ (blockRate_one _)
      (hhard g hg.1 hg.2.1 hg.2.2.1 hg.2.2.2)).trans ht2_hard_pow_le
  have hmain := stage_succ_fail_split E₃ succ3 Good3 (costHT2 s sk m st)
    (y2AtWidthQ j w : ℝ) (nextValAt quotes15 j : ℝ)
    ((ordinaryPrice 3 : ℝ) * ((Uniform2752.CountScreen.data 3).multiplier : ℝ) / 10 ^ 10)
    (hardPrice 3 : ℝ) (stageBadQ 3 : ℝ) ((stageBadQ 3 + stageVetoQ 3 : ℚ) : ℝ)
    (y2AtWidth_nonneg j w) (nextVal_nonneg j) hhard0 hord hhard_pt hbad hfail
  have hcoeff :
      (((ordinaryPrice 3 : ℝ) * ((Uniform2752.CountScreen.data 3).multiplier : ℝ) / 10 ^ 10 +
        (hardPrice 3 : ℝ) * (stageBadQ 3 : ℝ)) * (y2AtWidthQ j w : ℝ) +
       ((hardPrice 3 : ℝ) * ((stageBadQ 3 + stageVetoQ 3 : ℚ) : ℝ)) * (nextValAt quotes15 j : ℝ)) =
      (y3AtWidthQ j w : ℝ) := stage_joint_quote_coeff (3 : Fin 4) j w
  rw [hcoeff] at hmain
  have hE3_le :
      (𝔼 g : D → BitVec 256, if E₃ g then (1 : ℝ) else 0) ≤
      (𝔼 g : D → BitVec 256, if transcript s sk tree mark top i (m, g) = c ∧
        Uniform2752.PhysSelect.kind mk fs (g q₀) = .fresh w then (1 : ℝ) else 0) := by
    refine Finset.expect_le_expect fun g _ => ?_
    by_cases hg : E₃ g
    · have hs := hsub g hg.1 hg.2.1 hg.2.2.1 hg.2.2.2
      simp [hg, hg.1, hs]
    · simp only [if_neg hg]
      split_ifs <;> norm_num
  have hy3_0 : 0 ≤ (y3AtWidthQ j w : ℝ) := by
    rw [y3AtWidth_eq_aff]
    exact freshAff_nonneg j w
  exact hmain.trans (mul_le_mul_of_nonneg_left hE3_le hy3_0)

#print axioms owner_hard_pow_le
#print axioms ht0_hard_pow_le
#print axioms ht1_hard_pow_le
#print axioms ht2_hard_pow_le
#print axioms stage_succ_fail_split
#print axioms stage_joint_succ_fail_split
#print axioms stage_joint_quote_coeff
#print axioms stage_joint_price
#print axioms hstage0_of_coupling
#print axioms hstage1_of_coupling
#print axioms hstage2_of_coupling
#print axioms hstage3_of_coupling

end
end Alias29.U2752.LogCap.Price
