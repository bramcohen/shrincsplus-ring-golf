import Uniform2754HighSourceOrderedEventSpecialData
/-!
Glue from the per-date checks to `TabOK` (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

`tabOK_of_dateOK` : if `dateOK` holds at each date `t <= 45` (`cur` the row of date `t`, `nx` the row of date `t + 1`), the table is zero beyond
date 45, and the root factors are at least `D^4`, then `TabOK` holds.  So the 45 per-date checks (each a `decide +kernel` on literal rows)
give `TabOK` by reasoning only.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem tabOK_of_dateOK (D : ℕ) (tab : ℕ → ℕ → Bool → ℕ) (aN bN ppN GamN : ℕ → ℕ) (hD : 0 < D)
    (hdate : ∀ t, t ≤ 45 → dateOK D (ppN t) (aN t) (bN t) (GamN t) t (tab (t + 1)) (tab t))
    (hG1 : ∀ t, D ^ 4 ≤ GamN t) (hend : ∀ t, 45 < t → ∀ d e, tab t d e = 0) :
    TabOK D tab aN bN ppN GamN where
  hD := hD
  hA := fun t ht d hd e c => (hdate t ht).1 d hd e c
  hB := fun t ht1 ht e => (hdate t ht).2.1 ht1 e
  hC := fun t ht1 ht d hd e c h => (hdate t ht).2.2.1 ht1 d hd e c h
  hG := fun t _ ht e c => (hdate t ht).2.2.2 e c
  hG1 := hG1
  hEnd := hend

#print axioms tabOK_of_dateOK
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
