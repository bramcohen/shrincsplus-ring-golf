import Uniform2752InteriorBandRestrict

/-! First-root payment in the units of Bill.ranked_bound. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {ι ρ : Type} [Fintype ι] [Fintype ρ] [LinearOrder ρ]
  {M : Model ι ρ} {H : ρ → ℚ} {P : ι → ℚ} {v : ρ} {I : Finset ρ}

variable {a d : ι → ℚ} {m K D W : Finset ι} {g : ι → Option ι}

variable {w : Finset ι → ℚ} {u : ι → ℚ} {fee : ℚ}

def baseCost (M : Model ι ρ) (v : ρ) (r : ℚ) (m : Finset ι) :=
  M.κ v m * falling r M.B m.card

omit [Fintype ρ] in
theorem baseCost_nonneg (h : M.Hyp H P) (r : ℚ) (m : Finset ι) :
    0 ≤ M.baseCost v r m :=
  mul_nonneg (h.κ0 _ _) (div_nonneg (prod_nonneg fun _ _ => le_max_right _ _)
    (pow_nonneg h.B0.le _))

theorem first_payment (h : M.Hyp H P) (c : ρ → Conf ι) (r : ℚ)
    (a1 : ∀ x, 1 ≤ a x) (d0 : ∀ y, 0 ≤ d y)
    (cap : ∀ m ∈ M.Mon v, ∀ y ∈ K, ∑ x ∈ m ∩ D, M.reduced a y (some x) ≤ d y / M.B)
    (pay : ∀ W ⊆ K, ∑ m ∈ M.Mon v,
      M.baseCost v r m * (∏ x ∈ m, a x) * M.residual a (m \ D) W ≤
      fee * ∏ y ∈ W, u y / M.B) :
    ∑ cv ∈ univ.filter (M.compat v I c) with heads (M.nonheads I c) cv = K,
      M.κ v cv.1 * falling r M.B cv.1.card * ∏ y ∈ K, M.edge (cv.2 y) y ≤
      fee * ∏ y ∈ K, (d y + u y) / M.B := by
  have e (y : ι) : (d y + u y) / M.B = u y / M.B + d y / M.B := by
    rw [add_comm,add_div]
  simp_rw [e]
  exact (compatible_sum h c (baseCost_nonneg (v := v) h r)).trans
    (donors h a1 (baseCost_nonneg h r) (fun y => div_nonneg (d0 y) h.B0.le) cap pay)

#print axioms first_payment
end
end Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model
