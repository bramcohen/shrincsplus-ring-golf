import Mathlib

/-!
# Root elimination, part 1: the one-site deduction and its charge

Interior §5, *Deduction from a root* and *Elimination* (`docs/reduction/Uniform2754WorkerThreeInterior.md`),
for InteriorFold plan §3 (the paragraph after *Guard*).  Write `pos x = max x 0`.

* `deduct_site`: for `0 ≤ P ≤ P*`, `0 < P*`, `0 ≤ d`: `(P − d)₊ ≤ P · (P* − d)₊ / P*`.
* `deduct_prod`: a product over a monomial's sites in which every factor is at most its old price,
  and at least one factor is deducted, is at most the old product times `(P* − d)₊ / P*`.
  Discounting one site suffices, for any subset of its sites prescribed to donate.
* `deduct_poly`: summed over monomials with nonnegative coefficients, each feasible monomial
  (positive coefficient) having a site.
* `deduct_charge`: so `H_f` may be replaced by any `H′_f ≥ H_f · (P* − d)₊ / P*` (the rounded
  charge), and `deduct_zero`: when `P* = 0` every feasible deducted term is zero, so `H′_f = 0`.
* `flag_max`: a bound valid at each flag's vector `α_(t,f)` is valid at their coordinatewise
  maximum `α_t`, for any monotone bound.
* `order_of_lags`: an ordinary site of root `v` has date at most `v + 9`; an incoming edge from
  root `t` needs date at least `t + 10`; so `t < v`, and two sites of one root are never joined.
-/
namespace Short2755.Primary.RootGame.Alias29.Contacts.RootDeduct
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

def pos (x : ℚ) : ℚ := max x 0

theorem pos_nonneg (x : ℚ) : 0 ≤ pos x := le_max_right _ _

theorem pos_le {P d : ℚ} (P0 : 0 ≤ P) (d0 : 0 ≤ d) : pos (P - d) ≤ P := by
  unfold pos; apply max_le <;> linarith

/-- The one-site deduction. -/
theorem deduct_site {P Ps d : ℚ} (P0 : 0 ≤ P) (PP : P ≤ Ps) (Ps0 : 0 < Ps) (d0 : 0 ≤ d) :
    pos (P - d) ≤ P * (pos (Ps - d) / Ps) := by
  have r0 : 0 ≤ P * (pos (Ps - d) / Ps) :=
    mul_nonneg P0 (div_nonneg (pos_nonneg _) Ps0.le)
  unfold pos at *
  apply max_le _ r0
  by_cases h : Ps ≤ d
  · have : P - d ≤ 0 := by linarith
    linarith
  · push_neg at h
    rw [max_eq_left (by linarith : (0:ℚ) ≤ Ps - d)]
    rw [show P * ((Ps - d) / Ps) = P - P * d / Ps by field_simp]
    have : P * d / Ps ≤ d := by
      rw [div_le_iff₀ Ps0]; nlinarith
    linarith

variable {ι : Type}

/-- Discounting one site of a monomial. -/
theorem deduct_prod (S : Finset ι) (P Q : ι → ℚ) {Ps d : ℚ} (Ps0 : 0 < Ps) (d0 : 0 ≤ d)
    (P0 : ∀ s ∈ S, 0 ≤ P s) (PP : ∀ s ∈ S, P s ≤ Ps) (Q0 : ∀ s ∈ S, 0 ≤ Q s)
    (QP : ∀ s ∈ S, Q s ≤ P s) (s₀ : ι) (hs : s₀ ∈ S) (Qs : Q s₀ ≤ pos (P s₀ - d)) :
    ∏ s ∈ S, Q s ≤ (∏ s ∈ S, P s) * (pos (Ps - d) / Ps) := by
  rw [← mul_prod_erase S Q hs, ← mul_prod_erase S P hs]
  have r0 : 0 ≤ pos (Ps - d) / Ps := div_nonneg (pos_nonneg _) Ps0.le
  have a : Q s₀ ≤ P s₀ * (pos (Ps - d) / Ps) :=
    Qs.trans (deduct_site (P0 _ hs) (PP _ hs) Ps0 d0)
  have b : ∏ s ∈ S.erase s₀, Q s ≤ ∏ s ∈ S.erase s₀, P s :=
    prod_le_prod (fun s h => Q0 s (mem_of_mem_erase h)) (fun s h => QP s (mem_of_mem_erase h))
  have b0 : 0 ≤ ∏ s ∈ S.erase s₀, Q s := prod_nonneg fun s h => Q0 s (mem_of_mem_erase h)
  have a0 : 0 ≤ Q s₀ := Q0 _ hs
  calc Q s₀ * ∏ s ∈ S.erase s₀, Q s ≤ (P s₀ * (pos (Ps - d) / Ps)) * ∏ s ∈ S.erase s₀, P s :=
        mul_le_mul a b b0 (mul_nonneg (P0 _ hs) r0)
    _ = (P s₀ * ∏ s ∈ S.erase s₀, P s) * (pos (Ps - d) / Ps) := by ring

/-- The deduction summed over monomials. -/
theorem deduct_poly {M : Type} (T : Finset M) (coef : M → ℚ) (supp : M → Finset ι)
    (P : ι → ℚ) (Q : M → ι → ℚ) {Ps d : ℚ} (Ps0 : 0 < Ps) (d0 : 0 ≤ d)
    (c0 : ∀ m ∈ T, 0 ≤ coef m)
    (P0 : ∀ m ∈ T, ∀ s ∈ supp m, 0 ≤ P s) (PP : ∀ m ∈ T, ∀ s ∈ supp m, P s ≤ Ps)
    (Q0 : ∀ m ∈ T, ∀ s ∈ supp m, 0 ≤ Q m s) (QP : ∀ m ∈ T, ∀ s ∈ supp m, Q m s ≤ P s)
    (one : ∀ m ∈ T, coef m ≠ 0 → ∃ s ∈ supp m, Q m s ≤ pos (P s - d)) :
    ∑ m ∈ T, coef m * ∏ s ∈ supp m, Q m s ≤
      (∑ m ∈ T, coef m * ∏ s ∈ supp m, P s) * (pos (Ps - d) / Ps) := by
  rw [sum_mul]
  refine sum_le_sum fun m hm => ?_
  by_cases z : coef m = 0
  · simp [z]
  obtain ⟨s₀, hs, Qs⟩ := one m hm z
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (deduct_prod (supp m) P (Q m) Ps0 d0 (P0 m hm) (PP m hm) (Q0 m hm) (QP m hm) s₀ hs Qs)
    (c0 m hm)

/-- The deducted charge: any upper rounding of `H · (P* − d)₊ / P*`. -/
theorem deduct_charge {M : Type} (T : Finset M) (coef : M → ℚ) (supp : M → Finset ι)
    (P : ι → ℚ) (Q : M → ι → ℚ) {Ps d H H' : ℚ} (Ps0 : 0 < Ps) (d0 : 0 ≤ d)
    (c0 : ∀ m ∈ T, 0 ≤ coef m)
    (P0 : ∀ m ∈ T, ∀ s ∈ supp m, 0 ≤ P s) (PP : ∀ m ∈ T, ∀ s ∈ supp m, P s ≤ Ps)
    (Q0 : ∀ m ∈ T, ∀ s ∈ supp m, 0 ≤ Q m s) (QP : ∀ m ∈ T, ∀ s ∈ supp m, Q m s ≤ P s)
    (one : ∀ m ∈ T, coef m ≠ 0 → ∃ s ∈ supp m, Q m s ≤ pos (P s - d))
    (hH : ∑ m ∈ T, coef m * ∏ s ∈ supp m, P s ≤ H) (hH' : H * (pos (Ps - d) / Ps) ≤ H') :
    ∑ m ∈ T, coef m * ∏ s ∈ supp m, Q m s ≤ H' :=
  (deduct_poly T coef supp P Q Ps0 d0 c0 P0 PP Q0 QP one).trans
    ((mul_le_mul_of_nonneg_right hH (div_nonneg (pos_nonneg _) Ps0.le)).trans hH')

/-- A zero maximum: every feasible term vanishes, so the charge is zero. -/
theorem deduct_zero {M : Type} (T : Finset M) (coef : M → ℚ) (supp : M → Finset ι)
    (P : ι → ℚ) (Q : M → ι → ℚ) (PP : ∀ m ∈ T, ∀ s ∈ supp m, P s ≤ 0)
    (QP : ∀ m ∈ T, ∀ s ∈ supp m, Q m s ≤ P s) (Q0 : ∀ m ∈ T, ∀ s ∈ supp m, 0 ≤ Q m s)
    (one : ∀ m ∈ T, coef m ≠ 0 → (supp m).Nonempty) :
    ∑ m ∈ T, coef m * ∏ s ∈ supp m, Q m s = 0 := by
  refine sum_eq_zero fun m hm => ?_
  by_cases z : coef m = 0
  · simp [z]
  obtain ⟨s, hs⟩ := one m hm z
  have : Q m s = 0 := le_antisymm ((QP m hm s hs).trans (PP m hm s hs)) (Q0 m hm s hs)
  rw [prod_eq_zero hs this, mul_zero]

/-- The coordinatewise maximum over flags. -/
theorem flag_max {F K : Type} [Fintype F] [Nonempty F] (α : F → K → ℚ) (B : (K → ℚ) → ℚ)
    (mono : ∀ a b : K → ℚ, (∀ k, a k ≤ b k) → B a ≤ B b) (f : F) :
    B (α f) ≤ B (fun k => univ.sup' univ_nonempty (fun f' => α f' k)) :=
  mono _ _ fun k => le_sup' (fun f' => α f' k) (mem_univ f)

/-- The first ordinary lag is ten: donors are strictly earlier roots. -/
theorem order_of_lags {t v s : ℕ} (hv : s ≤ v + 9) (ht : t + 10 ≤ s) : t < v := by omega

#print axioms deduct_site
#print axioms deduct_prod
#print axioms deduct_poly
#print axioms deduct_charge
#print axioms deduct_zero
#print axioms flag_max
end
end Short2755.Primary.RootGame.Alias29.Contacts.RootDeduct
