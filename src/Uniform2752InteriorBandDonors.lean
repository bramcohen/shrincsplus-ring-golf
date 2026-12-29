import Uniform2752InteriorBandFiber

/-! Sum the marker and direct terms for a prescribed head set.
The only remaining sum involves injective choices of interior donors. -/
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

theorem donors (h : M.Hyp H P) (a1 : ∀ x, 1 ≤ a x)
    (w0 : ∀ m, 0 ≤ w m) (d0 : ∀ y, 0 ≤ d y)
    (cap : ∀ m ∈ M.Mon v, ∀ y ∈ K, ∑ x ∈ m ∩ D, M.reduced a y (some x) ≤ d y)
    (pay : ∀ W ⊆ K, ∑ m ∈ M.Mon v,
      w m * (∏ x ∈ m, a x) * M.residual a (m \ D) W ≤ fee * ∏ y ∈ W, u y) :
    ∑ m ∈ M.Mon v, w m * ∑ g ∈ injections m K, (∏ y ∈ K, M.edge (g y) y) ≤
      fee * ∏ y ∈ K, (u y + d y) := by
  have eq (m : Finset ι) :
      (∑ g ∈ injections m K, (∏ y ∈ K, M.edge (g y) y)) =
      ∑ W ∈ K.powerset, ∑ g ∈ injections m K with remaining K D g = W,
        (∏ y ∈ K, M.edge (g y) y) :=
    (sum_fiberwise_of_maps_to (fun g _ => mem_powerset.mpr
      (show remaining K D g ⊆ K from filter_subset _ _)) _).symm
  simp_rw [eq,mul_sum]
  rw [sum_comm,prod_add,mul_sum]
  refine sum_le_sum fun W hW => ?_
  have sub := mem_powerset.mp hW
  rw [← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pay W sub)
    (prod_nonneg fun y _ => d0 y))
  rw [sum_mul]
  refine sum_le_sum fun m hm => ?_
  rw [← mul_sum,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (fiber_bound h a1 sub (cap m hm)) (w0 m)

#print axioms donors
end
end Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model
