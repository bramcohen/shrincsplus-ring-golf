import HeavyHeadBound2752
import Uniform2752InteriorBandDirect

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X : Type} [Fintype X] [DecidableEq X]

open _root_.Short2755.Primary.RootGame.Alias29.Contacts.RootElim
namespace Head

/-- The complete triple has no interior selections and no endpoint discounts. -/
theorem triple (v : Root X) (P d : X → ℚ)
    (hp : ∀ x, 0 ≤ P x) (d0 : ∀ y, 0 ≤ d y)
    (cap : ∀ m, v.coeff m ≠ 0 → ∀ y, ∑ x ∈ m, v.edge x y ≤ d y)
    (pay : ∑ m ∈ (model v).Mon 0, weight v P m ≤ v.H) :
    jointHeads v P d := by
  have direct : ∀ m ∈ (model v).Mon 0, ∀ y,
      ∑ x ∈ m ∩ univ, (model v).reduced (fun _ => 1) y (some x) ≤ d y := by
    intro m hm y
    simpa [Model.reduced,Model.edge,model] using cap m (mem_filter.mp hm).2 y
  have interior : ∀ W : Finset X, ∑ m ∈ (model v).Mon 0,
      weight v P m * (∏ _x ∈ m, (1 : ℚ)) *
        (model v).residual (fun _ => 1) (m \ univ) W ≤ v.H * ∏ _y ∈ W, (0 : ℚ) := by
    intro W
    have cut (m : Finset X) : m \ univ = ∅ := sdiff_eq_empty_iff_subset.mpr (subset_univ _)
    simp_rw [cut]
    by_cases h : W = ∅
    · simpa [Model.residual,Model.injections_empty,h] using pay
    · simp [Model.residual,Model.injections_empty,h]
  simpa only [zero_add] using
    joint v P (fun _ => 1) d (fun _ => 0) univ hp (fun _ => le_rfl) d0 direct interior

end Head

#print axioms Head.triple
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
