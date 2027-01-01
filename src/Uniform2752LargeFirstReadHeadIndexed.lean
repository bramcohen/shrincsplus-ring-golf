import Uniform2752LargeFirstReadHeadDiscount

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I]

theorem direct_image (e : X → X → ℚ) (nn : ∀ x y, 0 ≤ e x y)
    (K : Finset X) (src : I → X) (inj : Function.Injective src)
    (a : I → ℚ) (d : X → ℚ) (ha : ∀ x, 1 ≤ a x)
    (cap : ∀ y ∈ K, ∑ x, e (src x) y / a x ≤ d y) :
    assignCost e K (univ.image src) ≤ (∏ x, a x) * ∏ y ∈ K, d y := by
  let fee := fun x => if h : ∃ i, src i = x then a h.choose else 1
  have eq (i : I) : fee (src i) = a i := by
    have h : ∃ j, src j = src i := ⟨i,rfl⟩
    rw [show fee (src i) = a h.choose from dif_pos h,inj h.choose_spec]
  have ge (x : X) : 1 ≤ fee x := by
    unfold fee
    split
    · exact ha _
    exact le_rfl
  have price (y : X) (hy : y ∈ K) : ∑ x ∈ univ.image src, e x y / fee x ≤ d y := by
    rw [sum_image inj.injOn]
    simp only [eq]
    exact cap y hy
  have h := direct_bound e nn K _ fee d ge price
  rwa [prod_image inj.injOn,show (∏ i, fee (src i)) = ∏ i, a i from
    prod_congr rfl fun i _ => eq i] at h

#print axioms direct_image
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
