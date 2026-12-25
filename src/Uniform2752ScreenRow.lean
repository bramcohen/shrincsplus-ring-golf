import Uniform2752Fold
import Uniform2752Screen
set_option autoImplicit false
/-! The count screen on the rows of `Uniform2752.Fold`: an admissible word whose number of positions
at their local top digit (`r.top c = r.width c - 1`) is at most `bound`. Statements only; `bound` is a
parameter (the adopted screen takes `bound = 2`). -/
namespace Uniform2752.Fold.Row
open Uniform2752.Screen

variable (r : Row)

/-- The screen on a row: at most `bound` of the `r.size` positions sit at their local top digit. -/
def Screens (bound : ℕ) (d : Digits) : Prop := Screened bound r.size r.top d

/-- Admissible and screened. -/
def Accepted (bound : ℕ) (d : Digits) : Prop := r.Admissible d ∧ r.Screens bound d

instance (bound : ℕ) (d : Digits) : Decidable (r.Screens bound d) := by
  unfold Screens; infer_instance

instance (bound : ℕ) (d : Digits) : Decidable (r.Accepted bound d) := by
  unfold Accepted; infer_instance

variable {r}

theorem Accepted.admissible {bound : ℕ} {d : Digits} (h : r.Accepted bound d) : r.Admissible d :=
  h.1

theorem Accepted.screens {bound : ℕ} {d : Digits} (h : r.Accepted bound d) : r.Screens bound d :=
  h.2

theorem Accepted.mono {a b : ℕ} {d : Digits} (h : r.Accepted a d) (hab : a ≤ b) : r.Accepted b d :=
  ⟨h.1, Uniform2752.Screen.Screened.mono h.2 hab⟩

theorem accepted_iff {bound : ℕ} {d : Digits} :
    r.Accepted bound d ↔ r.Admissible d ∧ (tops r.size r.top d).card ≤ bound :=
  Iff.rfl

/-- On a valid word a position is at its top digit exactly when its digit plus one is its width. -/
theorem top_eq_iff {d : Digits} (hv : r.Valid d) {c : ℕ} (hc : c < r.size) :
    d c = r.top c ↔ d c + 1 = r.width c := by
  have h := hv.1 c hc
  unfold top
  omega

/-- With no cut positions every width is the layer width, so the screen counts the layer's top digit
(the form of the legacy count `v.count (htW l - 1) ≤ 2`). -/
theorem top_of_cuts_zero (h0 : r.cuts = 0) (c : ℕ) : r.top c = htW r.layer - 1 := by
  unfold top width
  simp [h0]

theorem screens_of_cuts_zero {bound : ℕ} {d : Digits} (h0 : r.cuts = 0) :
    r.Screens bound d ↔
      (((Finset.range r.size).filter fun c => d c = htW r.layer - 1).card ≤ bound) := by
  unfold Screens Screened tops
  simp only [top_of_cuts_zero h0]

#print axioms Accepted.admissible
#print axioms Accepted.screens
#print axioms Accepted.mono
#print axioms accepted_iff
#print axioms top_eq_iff
#print axioms top_of_cuts_zero
#print axioms screens_of_cuts_zero
end Uniform2752.Fold.Row
