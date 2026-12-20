import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat

/-! Coefficientwise bounds for `P a b c d = (1+y)^a (1+x+y)^b (1+x+q y)^c (1+q x+q y)^d`
in `ℚ[y][x]` with `q = 1/3` (UNTESTED). Requested by bramcohen-w6 (BinBound) through primary:
all coefficients are nonnegative, `P a b c d <= P a (b+c) 0 d` coefficientwise, and coefficientwise
bounds between nonnegative polynomials are preserved under multiplication by `P`. -/

namespace WarmCore.Intake.Shadow

open Polynomial

/-- `x` is the outer variable, `y = C X` the inner one. -/
abbrev Poly2 := Polynomial (Polynomial ℚ)

/-- All coefficients nonnegative. -/
def NN (p : Poly2) : Prop := ∀ i j, 0 ≤ (p.coeff i).coeff j

/-- Coefficientwise order. -/
def LeC (p q : Poly2) : Prop := ∀ i j, (p.coeff i).coeff j ≤ (q.coeff i).coeff j

theorem coeff2_mul (p q : Poly2) (i j : ℕ) :
    ((p * q).coeff i).coeff j
      = ∑ x ∈ Finset.antidiagonal i, ∑ y ∈ Finset.antidiagonal j,
          (p.coeff x.1).coeff y.1 * (q.coeff x.2).coeff y.2 := by
  rw [Polynomial.coeff_mul, Polynomial.finset_sum_coeff]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Polynomial.coeff_mul]

theorem NN_mul {p q : Poly2} (hp : NN p) (hq : NN q) : NN (p * q) := by
  intro i j
  rw [coeff2_mul]
  exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => mul_nonneg (hp _ _) (hq _ _)

theorem NN_add {p q : Poly2} (hp : NN p) (hq : NN q) : NN (p + q) := by
  intro i j
  simp only [Polynomial.coeff_add]
  exact add_nonneg (hp i j) (hq i j)

theorem NN_pow {p : Poly2} (hp : NN p) (n : ℕ) : NN (p ^ n) := by
  induction n with
  | zero =>
    intro i j
    rw [pow_zero, Polynomial.coeff_one]
    split_ifs
    · rw [Polynomial.coeff_one]; split_ifs <;> norm_num
    · simp
  | succ n ih => rw [pow_succ]; exact NN_mul ih hp

theorem NN_C {u : Polynomial ℚ} (hu : ∀ j, 0 ≤ u.coeff j) : NN (C u) := by
  intro i j
  rw [Polynomial.coeff_C]
  split_ifs
  · exact hu j
  · simp

theorem NNi_one : ∀ j, 0 ≤ (1 : Polynomial ℚ).coeff j := by
  intro j; rw [Polynomial.coeff_one]; split_ifs <;> norm_num

theorem NNi_X : ∀ j, 0 ≤ (Polynomial.X : Polynomial ℚ).coeff j := by
  intro j; rw [Polynomial.coeff_X]; split_ifs <;> norm_num

theorem NNi_const {c : ℚ} (hc : 0 ≤ c) : ∀ j, 0 ≤ (Polynomial.C c).coeff j := by
  intro j; rw [Polynomial.coeff_C]; split_ifs <;> simp [hc]

theorem NN_one : NN (1 : Poly2) := by
  have h : (1 : Poly2) = C 1 := Polynomial.C_1.symm
  rw [h]; exact NN_C NNi_one

theorem NN_x : NN (X : Poly2) := by
  intro i j
  rw [Polynomial.coeff_X]
  split_ifs
  · rw [Polynomial.coeff_one]; split_ifs <;> norm_num
  · simp

theorem NN_y : NN (C Polynomial.X : Poly2) := NN_C NNi_X

theorem NN_q : NN (C (C (1 / 3 : ℚ)) : Poly2) := NN_C (NNi_const (by norm_num))

theorem LeC_refl (p : Poly2) : LeC p p := fun _ _ => le_rfl

theorem LeC_mul {p p' q q' : Poly2} (hp : NN p) (hq : NN q) (hpp : LeC p p') (hqq : LeC q q') :
    LeC (p * q) (p' * q') := by
  intro i j
  rw [coeff2_mul, coeff2_mul]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  exact mul_le_mul (hpp _ _) (hqq _ _) (hq _ _) (le_trans (hp _ _) (hpp _ _))

theorem LeC_pow {p p' : Poly2} (hp : NN p) (hpp : LeC p p') (n : ℕ) : LeC (p ^ n) (p' ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact LeC_refl _
  | succ n ih => rw [pow_succ, pow_succ]; exact LeC_mul (NN_pow hp n) hp ih hpp

theorem LeC_of_add {p r : Poly2} (hr : NN r) : LeC p (p + r) := by
  intro i j
  simp only [Polynomial.coeff_add]
  linarith [hr i j]

/-- The four factors, `q = 1/3`. -/
noncomputable def g1 : Poly2 := 1 + C Polynomial.X
noncomputable def g2 : Poly2 := 1 + X + C Polynomial.X
noncomputable def g3 : Poly2 := 1 + X + C (C (1 / 3 : ℚ)) * C Polynomial.X
noncomputable def g4 : Poly2 :=
  1 + C (C (1 / 3 : ℚ)) * X + C (C (1 / 3 : ℚ)) * C Polynomial.X

/-- The product of the request. -/
noncomputable def P (a b c d : ℕ) : Poly2 := g1 ^ a * g2 ^ b * g3 ^ c * g4 ^ d

theorem NN_g1 : NN g1 := NN_add NN_one NN_y
theorem NN_g2 : NN g2 := NN_add (NN_add NN_one NN_x) NN_y
theorem NN_g3 : NN g3 := NN_add (NN_add NN_one NN_x) (NN_mul NN_q NN_y)
theorem NN_g4 : NN g4 := NN_add (NN_add NN_one (NN_mul NN_q NN_x)) (NN_mul NN_q NN_y)

theorem NN_P (a b c d : ℕ) : NN (P a b c d) :=
  NN_mul (NN_mul (NN_mul (NN_pow NN_g1 a) (NN_pow NN_g2 b)) (NN_pow NN_g3 c)) (NN_pow NN_g4 d)

/-- The key fact: `1 + x + q y <= 1 + x + y` coefficientwise. -/
theorem LeC_g3_g2 : LeC g3 g2 := by
  have h : (C (C (2 / 3 : ℚ)) : Poly2) + C (C (1 / 3 : ℚ)) = 1 := by
    rw [← Polynomial.C_add, ← Polynomial.C_add]
    norm_num
  have e : g2 = g3 + C (C (2 / 3 : ℚ)) * C Polynomial.X := by
    unfold g2 g3
    linear_combination (-(C Polynomial.X : Poly2)) * h
  rw [e]
  exact LeC_of_add (NN_mul (NN_C (NNi_const (by norm_num))) NN_y)

/-- Request, part 1: nonnegativity and the bound by `P a (b+c) 0 d`. -/
theorem P_nonneg_le (a b c d : ℕ) (i j : ℕ) :
    0 ≤ ((P a b c d).coeff i).coeff j ∧
      ((P a b c d).coeff i).coeff j ≤ ((P a (b + c) 0 d).coeff i).coeff j := by
  refine ⟨NN_P a b c d i j, ?_⟩
  have hA : NN (g1 ^ a * g2 ^ b) := NN_mul (NN_pow NN_g1 a) (NN_pow NN_g2 b)
  have h1 : LeC (g1 ^ a * g2 ^ b * g3 ^ c) (g1 ^ a * g2 ^ b * g2 ^ c) :=
    LeC_mul hA (NN_pow NN_g3 c) (LeC_refl _) (LeC_pow NN_g3 LeC_g3_g2 c)
  have h2 : LeC (P a b c d) (g1 ^ a * g2 ^ b * g2 ^ c * g4 ^ d) :=
    LeC_mul (NN_mul hA (NN_pow NN_g3 c)) (NN_pow NN_g4 d) h1 (LeC_refl _)
  have e : P a (b + c) 0 d = g1 ^ a * g2 ^ b * g2 ^ c * g4 ^ d := by
    unfold P; rw [pow_add, pow_zero]; ring
  rw [e]
  exact h2 i j

/-- Request, part 2: coefficientwise bounds between nonnegative polynomials survive
multiplication by `P a b c d`. -/
theorem LeC_mul_P {p p' : Poly2} (hp : NN p) (hpp : LeC p p') (a b c d : ℕ) :
    LeC (p * P a b c d) (p' * P a b c d) :=
  LeC_mul hp (NN_P a b c d) hpp (LeC_refl _)

#print axioms NN_P
#print axioms LeC_g3_g2
#print axioms P_nonneg_le
#print axioms LeC_mul_P

end WarmCore.Intake.Shadow
