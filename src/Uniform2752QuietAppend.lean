import Mathlib.Algebra.BigOperators.Ring.Finset
import Uniform2752QuietLinear

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): fourth step of `QuietSurvivorLink` (docs/reduction/Uniform2754WorkerThreeQuiet.md §1,
"expanding the recurrence" `D_t = U^t D_a + ∑_r U^(t-1-r) I_r`): the bookkeeping the expansion needs.
Statement first. `Ui_append`: applying the bits of `cs ++ [c]` is applying `cs` and then `U c`. `vsum s f` is the
pointwise sum of a family of vectors over a finset. `U_vsum`, `Ui_vsum`: `U c` and `Ui cs` commute with `vsum`.
The hypotheses are jointly satisfiable (any bits, any family of vectors over any finset). -/

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset
set_option autoImplicit false
set_option maxHeartbeats 400000

/-- Pointwise sum of a family of count vectors. -/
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

theorem Ui_vsum {ι : Type} (cs : List ℕ) :
    ∀ (s : Finset ι) (f : ι → ℕ → ℕ), Ui cs (vsum s f) = vsum s (fun i => Ui cs (f i)) := by
  induction cs with
  | nil => intro s f; rfl
  | cons c cs ih =>
    intro s f
    simp only [Ui]
    rw [U_vsum]
    exact ih s (fun i => U c (f i))

#print axioms Ui_append
#print axioms U_vsum
#print axioms Ui_vsum
end Short2755.Primary.RootGame.Alias29.Reentry
