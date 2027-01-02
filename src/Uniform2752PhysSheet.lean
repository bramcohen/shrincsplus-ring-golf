import Uniform2752TariffRerun

/-!
The physical-order signing sheet of `docs/reduction/FSOwnerRedesign2752.md` ("Physical recurrence"),
with the caps as data. The stage chain runs owner innermost: starting at `z₇`, replace `y` by
`aᵢ y + fᵢ u` for `i = 0,1,2,3` (owner, HT0, HT1, HT2). The owner factors are `c α` and `c β` for
the owner price `c` of the digest's width. A previously successful HT phase pays its whole hard
factor `Hₖ`. The level price is

    yⱼ(u) = Y₃(Z,u) + (6j/5) Σᵢ₌₀..₂ mᵢ Yᵢ(Z,u) ∏ₖ₌ᵢ₊₁..₃ Hₖ

and the levels satisfy `zr ((1 − acc + acc j/360) Uⱼ + acc yⱼ(Uⱼ₊₁)) ≤ Uⱼ`.

* `Phys`: a `Sheet` (rows, layer offers, rates, acceptance, weights, `zr`), the power rows `own`
  (owner phase above the width row, `r^1250000` at the redesign) and `ht0` (HT0 hard factor,
  `r^1870411`), the shortage allowances `B` and failure rates `F` at stages 0 and 1, and levels `U`.
* `Phys.Valid`, `Phys.check`, `check_sound`.
* `Phys.Law`: skip mass and the paid total `acc · yⱼ(Uⱼ₊₁)`.
* `Law.bound`, `run_le`, `moment`, `remaining`: `R · run ≤ R^(BUDGET_SIGN − a₀)`.
* `Y_avg`, `Y_max`, `Y_nonneg`, `H_ge_one`: the averaging and width facts used by the plan step.
-/
set_option autoImplicit false

namespace Uniform2752.PhysSheet
open Alt131 (BUDGET_SIGN ZR)
open Uniform2754.Calls (R rate_one Width)
open Uniform2754.Calls.Retry (Frame Attempt widthIndex run)
open Uniform2752.Service.TariffRerun (Sheet)
open Finset BigOperators
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

abbrev Row := ℕ × ℕ × ℕ × ℕ × ℕ

/-- The value of a power row: `e / 10^12 · 2^b`. -/
def pw (x : Row) : ℚ := (x.2.2.2.2 : ℚ) / 10^12 * 2^x.2.1

theorem pw_nonneg (x : Row) : 0 ≤ pw x := by unfold pw; positivity

theorem pow_le_pw {x : Row} (h : Sheet.rowOK x = true) : R ^ x.1 ≤ (pw x : ℝ) := by
  obtain ⟨hd,he,hp⟩ := of_decide_eq_true h
  have g := Alias29.Signing.grid hd he hp
  unfold pw
  push_cast
  exact g

theorem z_eq (S : Sheet) (i : ℕ) : S.z i = pw (S.ws.getD i (0,0,0,1,0)) := rfl

theorem z_nonneg (S : Sheet) (i : ℕ) : 0 ≤ S.z i := by rw [z_eq]; exact pw_nonneg _
theorem Sr_nonneg (S : Sheet) (l : ℕ) : 0 ≤ S.Sr l := by unfold Sheet.Sr; positivity
theorem rate_nonneg (S : Sheet) (l : ℕ) : 0 ≤ S.rate l := by unfold Sheet.rate; positivity
theorem zT_nonneg (S : Sheet) (l : ℕ) : 0 ≤ S.zT l := z_nonneg S _
theorem zC_nonneg (S : Sheet) (l : ℕ) : 0 ≤ S.zC l := z_nonneg S _

theorem row_bound {ws : List Row} (hl : ws.length = 16) (ha : ws.all Sheet.rowOK = true)
    (i : ℕ) (hi : i < 16) : R ^ (ws.getD i (0,0,0,1,0)).1 ≤ (pw (ws.getD i (0,0,0,1,0)) : ℝ) := by
  have hl' : i < ws.length := by rw [hl]; exact hi
  refine pow_le_pw (List.all_eq_true.mp ha _ ?_)
  rw [← List.getElem_eq_getD (h := hl')]
  exact List.getElem_mem hl'

/-- The stratum masses relative to `acc`: matching `(b,c,d)`, `(c,d)`, `d`. -/
def mStrat : ℕ → ℚ
  | 0 => 6/2160 * (6/(4992*512))
  | 1 => 6/2160/512
  | _ => 6/2160

theorem mStrat_nonneg (k : ℕ) : 0 ≤ mStrat k := by
  unfold mStrat
  split <;> norm_num

/-- **The data of a physical-order sheet.** -/
structure Phys where
  S : Sheet
  own : Row
  ht0 : Row
  B : ℕ → ℚ
  F : ℕ → ℚ
  U : List ℕ

namespace Phys
variable (P : Phys)

def Z : ℚ := P.S.avg
def alpha : ℚ := P.S.Sr 0 + pw P.own * P.B 0
def beta : ℚ := pw P.own * P.F 0

/-- The success factors `aᵢ` of HT0, HT1, HT2. -/
def a : ℕ → ℚ
  | 1 => P.S.Sr 1 * P.S.zT 0 + pw P.ht0 * P.B 1
  | 2 => P.S.Sr 2 * P.S.zT 1
  | _ => P.S.Sr 3 * P.S.zT 2

/-- The failure factors `fᵢ` of HT0, HT1, HT2. -/
def f : ℕ → ℚ
  | 1 => pw P.ht0 * P.F 1
  | 2 => P.S.zC 2 * P.S.rate 2
  | _ => P.S.zC 3 * P.S.rate 3

/-- The hard factors `Hₖ` of a previously successful HT phase. -/
def H : ℕ → ℚ
  | 1 => pw P.ht0
  | 2 => P.S.zC 2
  | _ => P.S.zC 3

/-- Their exponents. -/
def hard : ℕ → ℕ
  | 1 => P.ht0.1
  | 2 => (P.S.ws.getD 10 (0,0,0,1,0)).1
  | _ => (P.S.ws.getD 11 (0,0,0,1,0)).1

/-- **The stage chain** with owner price `c`. -/
def Y : ℕ → ℚ → ℚ → ℚ
  | 0, c, u => c * P.alpha * P.S.z 7 + c * P.beta * u
  | i+1, c, u => P.a (i+1) * Y i c u + P.f (i+1) * u

/-- `∏ₖ₌ᵢ₊₁..₃ Hₖ`. -/
def tailH : ℕ → ℚ
  | 0 => P.H 1 * P.H 2 * P.H 3
  | 1 => P.H 2 * P.H 3
  | _ => P.H 3

/-- **The level price.** -/
def y (j : ℕ) (u : ℚ) : ℚ :=
  P.Y 3 P.Z u + (6 * j / 5) * (mStrat 0 * P.Y 0 P.Z u * P.tailH 0 +
    mStrat 1 * P.Y 1 P.Z u * P.tailH 1 + mStrat 2 * P.Y 2 P.Z u * P.tailH 2)

def Uq (j : ℕ) : ℚ := (P.U.getD j 0 : ℚ) / 10^6
def skipMass (j : ℕ) : ℚ := 1 - P.S.acc + P.S.acc * (j / 360)
def step (j : ℕ) (v u : ℚ) : ℚ := P.S.zr * (P.skipMass j * v + P.S.acc * P.y j u)

/-- **What a physical sheet must satisfy.** -/
def Valid : Prop :=
  (∀ j < 26, P.step j (P.Uq j) (P.Uq (j+1)) ≤ P.Uq j) ∧
  (∀ j ≤ 26, 1 ≤ P.Uq j) ∧
  P.S.z 0 * P.S.zr * P.Uq 0 < 2^16 ∧
  ZR ≤ P.S.zr ∧
  P.S.ws.length = 16 ∧ P.S.ws.all Sheet.rowOK = true ∧
  (P.S.ws.getD 0 (0,0,0,1,0)).1 ≤ BUDGET_SIGN ∧
  (P.S.ws.getD 7 (0,0,0,1,0)).1 = 154 ∧
  Sheet.rowOK P.own = true ∧ Sheet.rowOK P.ht0 = true ∧
  0 ≤ P.B 0 ∧ 0 ≤ P.B 1 ∧ 0 ≤ P.F 0 ∧ 0 ≤ P.F 1 ∧
  0 ≤ P.S.wt 0 ∧ 0 ≤ P.S.wt 1 ∧ 0 ≤ P.S.wt 2 ∧ P.S.wt 0 + P.S.wt 1 + P.S.wt 2 = 1 ∧
  0 ≤ P.S.acc ∧
  (∀ k < 3, P.S.z (k+1) ≤ 6/5 * P.Z) ∧
  1 ≤ P.S.z 7 ∧
  (∀ j < 26, ∀ k < 3, ∀ i < 3, 1 ≤ P.Y i (P.S.z (k+1)) (P.Uq (j+1)))

instance : Decidable P.Valid := by unfold Valid; infer_instance

def check : Bool := decide P.Valid

theorem check_sound (h : P.check = true) : P.Valid := of_decide_eq_true h

/-! ### Nonnegativity and the chain algebra -/

variable {P}

theorem Valid.B0 (hP : P.Valid) : 0 ≤ P.B 0 := hP.2.2.2.2.2.2.2.2.2.2.1
theorem Valid.B1 (hP : P.Valid) : 0 ≤ P.B 1 := hP.2.2.2.2.2.2.2.2.2.2.2.1
theorem Valid.F0 (hP : P.Valid) : 0 ≤ P.F 0 := hP.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Valid.F1 (hP : P.Valid) : 0 ≤ P.F 1 := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Valid.wsum (hP : P.Valid) : P.S.wt 0 + P.S.wt 1 + P.S.wt 2 = 1 :=
  hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Valid.wt0 (hP : P.Valid) : 0 ≤ P.S.wt 0 := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Valid.wt1 (hP : P.Valid) : 0 ≤ P.S.wt 1 := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Valid.wt2 (hP : P.Valid) : 0 ≤ P.S.wt 2 := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Valid.acc (hP : P.Valid) : 0 ≤ P.S.acc := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Valid.wmax (hP : P.Valid) : ∀ k < 3, P.S.z (k+1) ≤ 6/5 * P.Z :=
  hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Valid.z7 (hP : P.Valid) : 1 ≤ P.S.z 7 := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Valid.Yone (hP : P.Valid) :
    ∀ j < 26, ∀ k < 3, ∀ i < 3, 1 ≤ P.Y i (P.S.z (k+1)) (P.Uq (j+1)) :=
  hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
theorem Valid.Uone (hP : P.Valid) : ∀ j ≤ 26, 1 ≤ P.Uq j := hP.2.1
theorem Valid.row7 (hP : P.Valid) : (P.S.ws.getD 7 (0,0,0,1,0)).1 = 154 := hP.2.2.2.2.2.2.2.1

theorem alpha_nonneg (hP : P.Valid) : 0 ≤ P.alpha :=
  add_nonneg (Sr_nonneg _ _) (mul_nonneg (pw_nonneg _) hP.B0)

theorem beta_nonneg (hP : P.Valid) : 0 ≤ P.beta := mul_nonneg (pw_nonneg _) hP.F0

theorem a_nonneg (hP : P.Valid) (k : ℕ) : 0 ≤ P.a k := by
  unfold a
  split
  · exact add_nonneg (mul_nonneg (Sr_nonneg _ _) (zT_nonneg _ _)) (mul_nonneg (pw_nonneg _) hP.B1)
  · exact mul_nonneg (Sr_nonneg _ _) (zT_nonneg _ _)
  · exact mul_nonneg (Sr_nonneg _ _) (zT_nonneg _ _)

theorem f_nonneg (hP : P.Valid) (k : ℕ) : 0 ≤ P.f k := by
  unfold f
  split
  · exact mul_nonneg (pw_nonneg _) hP.F1
  · exact mul_nonneg (zC_nonneg _ _) (rate_nonneg _ _)
  · exact mul_nonneg (zC_nonneg _ _) (rate_nonneg _ _)

theorem H_nonneg (k : ℕ) : 0 ≤ P.H k := by
  unfold H
  split
  · exact pw_nonneg _
  · exact zC_nonneg _ _
  · exact zC_nonneg _ _

theorem tailH_nonneg (i : ℕ) : 0 ≤ P.tailH i := by
  unfold tailH
  split
  · exact mul_nonneg (mul_nonneg (H_nonneg 1) (H_nonneg 2)) (H_nonneg 3)
  · exact mul_nonneg (H_nonneg 2) (H_nonneg 3)
  · exact H_nonneg 3

/-- The slope of the chain in the owner price. -/
def K : ℕ → ℚ → ℚ
  | 0, u => P.alpha * P.S.z 7 + P.beta * u
  | i+1, u => P.a (i+1) * K i u

variable (P) in
theorem Y_affine (i : ℕ) (c u : ℚ) : P.Y i c u = c * P.K i u + P.Y i 0 u := by
  induction i with
  | zero => simp only [Y, K]; ring
  | succ i ih => simp only [Y, K]; rw [ih]; ring

theorem K_nonneg (hP : P.Valid) {u : ℚ} (hu : 0 ≤ u) (i : ℕ) : 0 ≤ P.K i u := by
  induction i with
  | zero =>
    exact add_nonneg (mul_nonneg (alpha_nonneg hP) (z_nonneg _ _)) (mul_nonneg (beta_nonneg hP) hu)
  | succ i ih => exact mul_nonneg (a_nonneg hP _) ih

theorem Y0_nonneg (hP : P.Valid) {u : ℚ} (hu : 0 ≤ u) (i : ℕ) : 0 ≤ P.Y i 0 u := by
  induction i with
  | zero => simp [Y]
  | succ i ih => exact add_nonneg (mul_nonneg (a_nonneg hP _) ih) (mul_nonneg (f_nonneg hP _) hu)

theorem Y_nonneg (hP : P.Valid) {c u : ℚ} (hc : 0 ≤ c) (hu : 0 ≤ u) (i : ℕ) : 0 ≤ P.Y i c u := by
  rw [Y_affine]
  exact add_nonneg (mul_nonneg hc (K_nonneg hP hu i)) (Y0_nonneg hP hu i)

theorem Z_nonneg (hP : P.Valid) : 0 ≤ P.Z := by
  unfold Z Sheet.avg
  have := z_nonneg P.S 1; have := z_nonneg P.S 2; have := z_nonneg P.S 3
  have := hP.wt0; have := hP.wt1; have := hP.wt2
  positivity

/-- **The largest owner price** costs at most `6/5` of the average. -/
theorem Y_max (hP : P.Valid) {c u : ℚ} (hc : c ≤ 6/5 * P.Z) (hu : 0 ≤ u) (i : ℕ) :
    P.Y i c u ≤ 6/5 * P.Y i P.Z u := by
  rw [Y_affine P i c, Y_affine P i P.Z]
  have k := K_nonneg hP hu i
  have y0 := Y0_nonneg hP hu i
  nlinarith

/-- **Averaging over the width** replaces the owner price by `Z`. -/
theorem Y_avg (hP : P.Valid) (i : ℕ) (u : ℚ) :
    P.S.wt 0 * P.Y i (P.S.z 1) u + P.S.wt 1 * P.Y i (P.S.z 2) u + P.S.wt 2 * P.Y i (P.S.z 3) u =
      P.Y i P.Z u := by
  rw [Y_affine P i (P.S.z 1), Y_affine P i (P.S.z 2), Y_affine P i (P.S.z 3), Y_affine P i P.Z]
  unfold Z Sheet.avg
  linear_combination (P.Y i 0 u) * hP.wsum

theorem pow_le_H (hP : P.Valid) (k : ℕ) : R ^ P.hard k ≤ (P.H k : ℝ) := by
  have hl := hP.2.2.2.2.1
  have ha := hP.2.2.2.2.2.1
  unfold hard H
  split
  · exact pow_le_pw hP.2.2.2.2.2.2.2.2.2.1
  · exact row_bound hl ha 10 (by decide)
  · exact row_bound hl ha 11 (by decide)

theorem H_ge_one (hP : P.Valid) (k : ℕ) : (1 : ℝ) ≤ P.H k :=
  (one_le_pow₀ rate_one).trans (pow_le_H hP k)

theorem pow_le_z7 (hP : P.Valid) : R ^ 154 ≤ (P.S.z 7 : ℝ) := by
  have g := row_bound hP.2.2.2.2.1 hP.2.2.2.2.2.1 7 (by decide)
  rwa [hP.row7] at g

/-! ### The frame law and the run -/

variable {H Ω : Type} [Fintype Ω]

/-- The paid part of a frame at continuation `u`. -/
def paidCost (u : ℝ) (x : Frame H) : ℝ :=
  x.newCost .w16 u + x.newCost .w32 u + x.newCost .w64 u + x.oldCost u

variable (P) in
/-- **The frame law of a physical sheet** at level `j`. -/
structure Law (draw : Ω → Frame H) (j : ℕ) : Prop where
  skip : (𝔼 x, (draw x).skipped) ≤ (P.skipMass j : ℝ)
  paid : (𝔼 x, paidCost (P.Uq (j+1) : ℝ) (draw x)) ≤ ((P.S.acc * P.y j (P.Uq (j+1)) : ℚ) : ℝ)

omit [Fintype Ω] in
private theorem pay_mono (a : Attempt H) {u : H → ℝ} {b : ℝ}
    (hu : ∀ h, u h ≤ b) : a.pay u ≤ a.pay (fun _ => b) := by
  unfold Attempt.pay
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (zero_le_one.trans rate_one) _)
  cases a.retry with
  | none => exact le_rfl
  | some h => exact hu h

omit [Fintype Ω] in
private theorem split_pay (x : Frame H) {v u : H → ℝ} {a b : ℝ}
    (hv : ∀ h, v h ≤ a) (hu : ∀ h, u h ≤ b) :
    x.pay v u ≤ x.skipped * a + paidCost b x := by
  cases x with
  | skip h => simpa [Frame.pay,Frame.skipped,Frame.newCost,Frame.oldCost,paidCost] using hv h
  | fresh w t =>
    cases w <;> simpa [Frame.pay,Frame.skipped,Frame.newCost,Frame.oldCost,paidCost] using
      pay_mono t hu
  | old t => simpa [Frame.pay,Frame.skipped,Frame.newCost,Frame.oldCost,paidCost] using pay_mono t hu

theorem Law.bound (hP : P.Valid) {draw : Ω → Frame H} {j : ℕ} (law : P.Law draw j) (hj : j < 26)
    {v u : H → ℝ} (hv : ∀ h, v h ≤ (P.Uq j : ℝ)) (hu : ∀ h, u h ≤ (P.Uq (j+1) : ℝ)) :
    R * (𝔼 x, (draw x).pay v u) ≤ (P.Uq j : ℝ) := by
  have ha : 0 ≤ (P.Uq j : ℝ) := by exact_mod_cast zero_le_one.trans (hP.Uone j hj.le)
  set c : ℚ := P.skipMass j * P.Uq j + P.S.acc * P.y j (P.Uq (j+1)) with hc
  have e : (𝔼 x, (draw x).pay v u) ≤ (c : ℝ) := by
    refine (Finset.expect_le_expect (s := Finset.univ) fun x _ =>
      split_pay (draw x) hv hu).trans ?_
    rw [expect_add_distrib, ← expect_mul, hc, Rat.cast_add, Rat.cast_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right law.skip ha) law.paid
  by_cases cn : 0 ≤ (c : ℝ)
  case neg =>
    exact (mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans rate_one)
      (e.trans (le_of_not_ge cn))).trans ha
  have hR : R ≤ (P.S.zr : ℝ) :=
    Alias29.Signing.rate_le.trans (by exact_mod_cast hP.2.2.2.1)
  refine (mul_le_mul_of_nonneg_left e (zero_le_one.trans rate_one)).trans ?_
  refine (mul_le_mul_of_nonneg_right hR cn).trans ?_
  rw [← Rat.cast_mul]
  exact Rat.cast_le.mpr (hP.1 j hj)

theorem run_le (hP : P.Valid) (draw : ℕ → ℕ → H → Ω → Frame H)
    (law : ∀ n j h, j < 26 → P.Law (draw n j h) j)
    (n j : ℕ) (hj : j ≤ 26) (h : H) : run draw n j h ≤ (P.Uq j : ℝ) := by
  induction n generalizing j h with
  | zero => simpa [run] using (Rat.cast_le (K := ℝ)).mpr (hP.Uone j hj)
  | succ n ih =>
    rw [run]
    split
    · rename_i lt
      exact (law n j h lt).bound hP lt (ih j hj) (ih _ lt)
    · simpa using (Rat.cast_le (K := ℝ)).mpr (hP.Uone j hj)

theorem moment (hP : P.Valid) (draw : ℕ → ℕ → H → Ω → Frame H)
    (law : ∀ n j h, j < 26 → P.Law (draw n j h) j)
    (n : ℕ) (h : H) {top : ℝ} (ht : 0 ≤ top) (htop : top ≤ (P.S.z 0 : ℝ)) :
    top * R * run draw n 0 h < (2 : ℝ)^16 := by
  have hr := zero_le_one.trans rate_one
  have hU : 0 ≤ (P.Uq 0 : ℝ) := by exact_mod_cast zero_le_one.trans (hP.Uone 0 (by decide))
  have hR : R ≤ (P.S.zr : ℝ) :=
    Alias29.Signing.rate_le.trans (by exact_mod_cast hP.2.2.2.1)
  refine (mul_le_mul_of_nonneg_left (run_le hP draw law n 0 (by decide) h)
    (mul_nonneg ht hr)).trans_lt ?_
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul htop hR hr (ht.trans htop)) hU).trans_lt ?_
  exact_mod_cast hP.2.2.1

/-- **The remaining-budget bound** for a physical sheet, with `a₀` its first row's exponent. -/
theorem remaining (hP : P.Valid) (draw : ℕ → ℕ → H → Ω → Frame H)
    (law : ∀ n j h, j < 26 → P.Law (draw n j h) j)
    (n : ℕ) (h : H) :
    R * run draw n 0 h ≤ R ^ (BUDGET_SIGN - (P.S.ws.getD 0 (0,0,0,1,0)).1) := by
  set a₀ := (P.S.ws.getD 0 (0,0,0,1,0)).1 with ha₀
  have p := zero_lt_one.trans_le rate_one
  have bound := moment hP draw law n h (pow_nonneg p.le a₀)
    (row_bound hP.2.2.2.2.1 hP.2.2.2.2.2.1 0 (by decide))
  apply le_of_mul_le_mul_left _ (pow_pos p a₀)
  rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hP.2.2.2.2.2.2.1]
  refine bound.le.trans_eq ?_
  rw [R, Alias29.Signing.rate_pow, ← Real.rpow_natCast (2:ℝ) 16]
  norm_num [BUDGET_SIGN]

end Phys
end
end Uniform2752.PhysSheet
