import Uniform2752InteriorBandReleaseExcess
import Uniform2752InteriorBandExitBudget

/-! Extract just the excess of an exit transition. For an ordinary
site the only relevant lag is ten. A guard also permits lag nine. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Labels.Fresh
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Finset
set_option autoImplicit false

def exitCost (x t s z : ℕ) := released (2^(s-(t+1))*x) (s-(t+1)) z

theorem cost_support {x t s z : ℕ} {g : Bool}
    (sep : reaches x (s-(t+1)) z → (if g then 9 else 10) ≤ s-(t+1))
    (big : 1 < exitCost x t s z) :
    exitsAt s t g ∧ exitCost x t s z ≤ if g then 4 else 2 := by
  have lo : (if g then 9 else 10) ≤ s-(t+1) := by
    apply sep
    apply reach_of_fiber
    by_contra e
    have none := not_nonempty_iff_eq_empty.mp e
    norm_num [exitCost,released,none] at big
  have hi : s-(t+1) ≤ 10 := by
    by_contra! h
    exact big.not_ge (long_lag _ _ _ h)
  have bound : exitCost x t s z ≤ 2^(11-(s-(t+1))) := short_lag _ _ _ hi
  unfold exitsAt
  cases g
  · change 10 ≤ s-(t+1) at lo
    rw [show s-(t+1) = 10 by omega] at bound
    exact ⟨Or.inl (by omega),by norm_num at bound ⊢; exact bound⟩
  change 9 ≤ s-(t+1) at lo
  refine ⟨by simp only [true_and]; omega,?_⟩
  rcases (show s-(t+1) = 9 ∨ s-(t+1) = 10 by omega) with h|h <;>
    rw [h] at bound <;> norm_num at bound ⊢ <;> linarith

#print axioms cost_support
end Short2755.Primary.RootGame.Alias29.Contacts.Labels.Fresh
