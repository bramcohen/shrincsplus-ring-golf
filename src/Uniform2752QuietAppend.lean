import Mathlib.Algebra.BigOperators.Ring.Finset
import Uniform2752QuietLinear
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset
set_option autoImplicit false
set_option maxHeartbeats 400000
def vsum {ι : Type} (s : Finset ι) (f : ι → ℕ → ℕ) : ℕ → ℕ := fun r => ∑ i ∈ s, f i r
theorem Ui_append (c : ℕ) : ∀ (cs : List ℕ) (p : ℕ → ℕ), Ui (cs ++ [c]) p = U c (Ui cs p) := by
 intro cs
 induction cs with
 | nil => intro p; rfl
 | cons c0 cs ih => intro p; exact ih (U c0 p)
theorem U_vsum {ι : Type} (c : ℕ) (s : Finset ι) (f : ι → ℕ → ℕ) :
  U c (vsum s f) = vsum s (fun i => U c (f i)) := by
 funext r
 simp only [U, vsum]
 rw [Finset.sum_add_distrib]
#print axioms Ui_append
#print axioms U_vsum
end Short2755.Primary.RootGame.Alias29.Reentry
