import Uniform2754HighSourceOrderedEventOrdFirstOccSum
import Uniform2754HighSourceOrderedEventOrdFlagBound
/-!
The flagged upper bound on a four-site window, assembled (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.
Imports OrdFirstOccSum (`flag_first_occ_sum`) and OrdFlagBound (`flag_bound_four`), both integrated.

`flagged_upper_four` : for a finite family `T`, predicates `p1 .. p4` (site `x_k` occupied in `S'`), `1 <= X` and a nonnegative-free weight `w`,
if the no-site-occupied sum is at most `B0` and the four first-occupied sums are at most `B1 .. B4`, then
`sum_T (if no p_k then 1 else X) * w <= B0 + X * (B1 + B2 + B3 + B4)`.
The plain-sum decomposition `sum w = Z0 + T1 + .. + T4` is obtained from `flag_first_occ_sum` at `X = 0` (the flag is then the indicator of "no p_k").
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical

theorem flagged_upper_four {α : Type*} (T : Finset α) (p1 p2 p3 p4 : α → Prop) (X : ℝ) (hX : 1 ≤ X)
    (w : α → ℝ) (B0 B1 B2 B3 B4 : ℝ)
    (h0 : ∑ s ∈ T with (¬ p1 s ∧ ¬ p2 s ∧ ¬ p3 s ∧ ¬ p4 s), w s ≤ B0)
    (h1 : ∑ s ∈ T with p1 s, w s ≤ B1)
    (h2 : ∑ s ∈ T with (¬ p1 s ∧ p2 s), w s ≤ B2)
    (h3 : ∑ s ∈ T with (¬ p1 s ∧ ¬ p2 s ∧ p3 s), w s ≤ B3)
    (h4 : ∑ s ∈ T with (¬ p1 s ∧ ¬ p2 s ∧ ¬ p3 s ∧ p4 s), w s ≤ B4) :
    ∑ s ∈ T, (if (¬ p1 s ∧ ¬ p2 s ∧ ¬ p3 s ∧ ¬ p4 s) then (1 : ℝ) else X) * w s ≤ B0 + X * (B1 + B2 + B3 + B4) := by
  have hF := flag_first_occ_sum T p1 p2 p3 p4 X w
  have hZ := flag_first_occ_sum T p1 p2 p3 p4 0 w
  have hZ0 : ∑ s ∈ T, (if (¬ p1 s ∧ ¬ p2 s ∧ ¬ p3 s ∧ ¬ p4 s) then (1 : ℝ) else 0) * w s =
      ∑ s ∈ T with (¬ p1 s ∧ ¬ p2 s ∧ ¬ p3 s ∧ ¬ p4 s), w s := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h : (¬ p1 s ∧ ¬ p2 s ∧ ¬ p3 s ∧ ¬ p4 s) <;> simp [h]
  rw [hZ0] at hZ
  exact flag_bound_four X _ _ _ _ _ _ _ B0 B1 B2 B3 B4 hX (by linarith) hF h0 h1 h2 h3 h4

#print axioms flagged_upper_four
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
