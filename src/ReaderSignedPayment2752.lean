import ReaderPath2752

/-! Signed rational allowances for the global reader budget.
See ReaderOuterCount2752.md. Only Z needs to be nonnegative among
the five auxiliary columns. The launch bound is over the whole grid. -/

namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.SignedPayment
open Short2755.Windows (floorQ)
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option exponentiation.threshold 2000

abbrev Grid (Ω : Type) := Ω → Fin (2^128) → Fin (2^128) → ℚ

variable {Ω : Type} [Fintype Ω] (Us : Ω → Prop) (Jx : Ω → ℚ) (D M A T : Grid Ω)

def total (X : Grid Ω) : ℚ := ∑ ω, ∑ a, ∑ s, X ω a s

def middle (M : Grid Ω) : Grid Ω := fun ω a s => M ω a s / readerGamma

def balance : Grid Ω := fun ω a s =>
  (T ω a s - (floorQ * Jx ω + D ω a s + readerGamma' * middle M ω a s + A ω a s)) / floorQ

def allowance : Grid Ω := fun ω a s =>
  (balance Jx D M A T ω a s + 3115008 * 2^40 * ind (¬ Us ω)) / 119808 + M ω a s

def correction (ω : Ω) : ℚ :=
  3115008 * 2^40 * ((2^128 : ℕ) * (2^128 : ℕ) : ℚ) * ind (¬ Us ω)

def base (Ω : Type) [Fintype Ω] : ℚ :=
  ((Fintype.card Ω : ℚ) * (2^128 * 2^128)) / 2^1500

structure Bounds (launch : ℚ) (H Z U K star : Grid Ω) : Prop where
  z0 : ∀ ω a s, 0 ≤ Z ω a s
  eD : total D ≤ total H
  eM : total M ≤ readerGamma * total Z
  eA : total A ≤ total U
  budget : ∀ ω a s, floorQ * Jx ω + H ω a s + readerGamma' * Z ω a s +
    U ω a s + floorQ * star ω a s ≤ T ω a s
  hI_pop : launch ≤ base Ω + 119808 * floorQ * total K
  hKb : ∀ ω, 119808 * (∑ a, ∑ s, K ω a s) ≤ (∑ a, ∑ s, star ω a s) +
    119808 * (∑ a, ∑ s, M ω a s) + correction Us ω

private theorem gamma_pos : 0 < readerGamma := by decide +kernel
private theorem floor_pos : 0 < floorQ := by decide +kernel

theorem middle_total : total M = readerGamma * total (middle M) := by
  unfold total
  simp only [mul_sum]
  refine sum_congr rfl fun ω _ => sum_congr rfl fun a _ => sum_congr rfl fun s _ => ?_
  rw [middle, mul_comm, div_mul_cancel₀ _ gamma_pos.ne']

omit [Fintype Ω] in
theorem exact_budget (ω : Ω) (a s : Fin (2^128)) :
    floorQ * Jx ω + D ω a s + readerGamma' * middle M ω a s + A ω a s +
      floorQ * balance Jx D M A T ω a s = T ω a s := by
  rw [balance, mul_comm floorQ (_ / floorQ), div_mul_cancel₀ _ floor_pos.ne']
  ring

omit [Fintype Ω] in
theorem exact_correction (ω : Ω) :
    119808 * (∑ a, ∑ s, allowance Us Jx D M A T ω a s) =
      (∑ a, ∑ s, balance Jx D M A T ω a s) +
      119808 * (∑ a, ∑ s, M ω a s) + correction Us ω := by
  have point (a s : Fin (2^128)) :
      119808 * allowance Us Jx D M A T ω a s =
        balance Jx D M A T ω a s + 119808 * M ω a s + 3115008 * 2^40 * ind (¬ Us ω) := by
    unfold allowance
    ring
  simp only [mul_sum, point, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, correction]
  push_cast
  ring

variable {launch : ℚ}

theorem sufficient (m0 : ∀ ω a s, 0 ≤ M ω a s)
    (h : launch ≤ base Ω + 119808 * floorQ * total (allowance Us Jx D M A T)) :
    Bounds Us Jx D M A T launch D (middle M) A (allowance Us Jx D M A T)
      (balance Jx D M A T) :=
  ⟨fun ω a s => div_nonneg (m0 ω a s) gamma_pos.le, le_rfl, (middle_total M).le, le_rfl,
    fun ω a s => (exact_budget Jx D M A T ω a s).le, h,
    fun ω => (exact_correction Us Jx D M A T ω).le⟩

/-- No other choice of the five auxiliary columns gives a larger
population allowance. This uses the per-row correction before summing. -/
theorem maximal {H Z U K star : Grid Ω} (b : Bounds Us Jx D M A T launch H Z U K star) :
    total K ≤ total (allowance Us Jx D M A T) := by
  have mid : readerGamma' * total (middle M) ≤ readerGamma' * total Z := by
    have h := b.eM
    rw [middle_total M] at h
    unfold readerGamma'
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have step (ω : Ω) (a s : Fin (2^128)) :
      H ω a s + readerGamma' * Z ω a s + U ω a s + floorQ * star ω a s ≤
      D ω a s + readerGamma' * middle M ω a s + A ω a s +
        floorQ * balance Jx D M A T ω a s := by
    linarith only [b.budget ω a s, exact_budget Jx D M A T ω a s]
  have agg : total H + readerGamma' * total Z + total U + floorQ * total star ≤
      total D + readerGamma' * total (middle M) + total A +
        floorQ * total (balance Jx D M A T) := by
    have h := sum_le_sum fun ω (_ : ω ∈ univ) =>
      sum_le_sum fun a (_ : a ∈ univ) =>
        sum_le_sum fun s (_ : s ∈ univ) => step ω a s
    simpa only [total, sum_add_distrib, mul_sum] using h
  have star_le : total star ≤ total (balance Jx D M A T) := by
    apply le_of_mul_le_mul_left _ floor_pos
    linarith only [agg, mid, b.eD, b.eA]
  have row (ω : Ω) :
      119808 * (∑ a, ∑ s, K ω a s) + (∑ a, ∑ s, balance Jx D M A T ω a s) ≤
      119808 * (∑ a, ∑ s, allowance Us Jx D M A T ω a s) +
        (∑ a, ∑ s, star ω a s) := by
    linarith only [b.hKb ω, exact_correction Us Jx D M A T ω]
  have allRows : 119808 * total K + total (balance Jx D M A T) ≤
      119808 * total (allowance Us Jx D M A T) + total star := by
    simpa only [total, sum_add_distrib, mul_sum] using
      (sum_le_sum fun ω (_ : ω ∈ univ) => row ω)
  linarith only [allRows, star_le]

theorem feasible_iff (m0 : ∀ ω a s, 0 ≤ M ω a s) :
    (∃ H Z U K star, Bounds Us Jx D M A T launch H Z U K star) ↔
      launch ≤ base Ω + 119808 * floorQ * total (allowance Us Jx D M A T) := by
  constructor
  · rintro ⟨H, Z, U, K, star, b⟩
    exact b.hI_pop.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (maximal Us Jx D M A T b) (mul_nonneg (by norm_num) floor_pos.le)))
  · intro h
    exact ⟨_, _, _, _, _, sufficient Us Jx D M A T m0 h⟩

#print axioms middle_total
#print axioms exact_budget
#print axioms exact_correction
#print axioms sufficient
#print axioms maximal
#print axioms feasible_iff
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.SignedPayment

namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.SignedPayment
open Finset
open Short2755.Windows (floorQ)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2000

variable {Ω : Type} [Fintype Ω] (Us : Ω → Prop) (Jx : Ω → ℚ) (D M A T : Grid Ω)

/-- Total charge excluding forced launches and misses. -/
def charges : ℚ :=
  floorQ * total (fun ω _ _ => Jx ω) + total D +
    (1 + 1/2^60 - 119808 * floorQ) * total M + total A

def credit : ℚ :=
  base Ω + total T + floorQ * (∑ ω, correction Us ω)

theorem accounting :
    base Ω + 119808 * floorQ * total (allowance Us Jx D M A T) +
      charges Jx D M A = credit Us T := by
  have budget : floorQ * total (fun ω _ _ => Jx ω) + total D +
      readerGamma' * total (middle M) + total A +
      floorQ * total (balance Jx D M A T) = total T := by
    unfold total
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun ω _ => sum_congr rfl fun j _ =>
      sum_congr rfl fun k _ => exact_budget Jx D M A T ω j k
  rw [readerGamma', mul_assoc _ readerGamma, ← middle_total] at budget
  have corr : 119808 * total (allowance Us Jx D M A T) =
      total (balance Jx D M A T) + 119808 * total M + ∑ ω, correction Us ω := by
    unfold total
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun ω _ => exact_correction Us Jx D M A T ω
  unfold charges credit
  rw [mul_comm 119808 floorQ, mul_assoc floorQ 119808, corr, ← budget]
  ring

theorem two_bounds (P U B : ℚ) :
    P + max 0 (U - B) ≤ base Ω + 119808 * floorQ * total (allowance Us Jx D M A T) ↔
    charges Jx D M A + P ≤ credit Us T ∧
    charges Jx D M A + P + U ≤ credit Us T + B := by
  rw [← accounting Us Jx D M A T, add_max, max_le_iff]
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith only [h, k]

#print axioms accounting
#print axioms two_bounds
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.SignedPayment
