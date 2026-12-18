import Uniform2754HighSourceOrderedEventOrdRec
import Uniform2754HighSourceOrderedEventOrdLabProof
/-!
The labelled product bound with horizon, in the form `LabelledBound` of `...OrdRec`
(clyde-highdeep).  No `sorry`.  Additive.  Imports `...OrdRec` and `...OrdLabProof`.

* `labelledBound_holds` : `LabelledBound q r F roots a b N`, from `GCp_le_labelled_hor`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem labelledBound_holds {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site)
    {a b : ℕ → ℚ} (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) (hroot1 : ∀ t, (roots t).card ≤ 1)
    (N : ℕ) : LabelledBound q r F roots a b N := by
  intro P S Rc hS0 hRc0 hHit hForced hEv hGenC hGen0 hRcZ hRcS n t T Q htn hQ
  exact GCp_le_labelled_hor hr roots ha hb hroot1 N P S Rc hS0 hRc0 hHit hForced hEv hGenC
    hGen0 hRcZ hRcS n t T Q htn hQ

#print axioms labelledBound_holds
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
