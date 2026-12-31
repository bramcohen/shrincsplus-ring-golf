import Alias29ContactsGuardLaw
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Finset PhysicalRanks
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
noncomputable section
variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X]
theorem count_le_mass (p : X → Path) (S : Finset X) (M : ℚ) (c r : Site)
  (hM : (S.card : ℚ) ≤ M) : (countSite p S r : ℚ) ≤ M * distribution p S M c r := by
 have nz : 0 ≤ M := (Nat.cast_nonneg S.card).trans hM
 have f : (S.card : ℚ) / M ≤ 1 := div_le_one_of_le₀ hM nz
 have pos (r : Site) : 0 ≤ (if r = c + 1 then 1 - S.card / M else 0) := by
  split <;> linarith
 have cc : (countSite p S r : ℚ) ≤ S.card := by
  exact_mod_cast card_filter_le S (fun x => (p x).site 44 = r)
 rw [distribution, mul_add]
 by_cases a : M = 0
 · rw [a, zero_mul, zero_mul, add_zero]
   exact cc.trans (hM.trans a.le)
 rw [mul_div_cancel₀ _ a]
 exact le_add_of_nonneg_right (mul_nonneg nz (pos _))
#print axioms count_le_mass
end
end Short2755.Primary.RootGame.Alias29.Reentry
