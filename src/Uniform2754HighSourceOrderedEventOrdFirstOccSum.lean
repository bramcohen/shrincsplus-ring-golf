import Uniform2754HighSourceOrderedEventOrdFirstOcc
/-!
The first-occupied decomposition as a sum identity (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.
Stacked on OrdFirstOcc (branch bramcohen/amine-s1-OrdFirstOcc); build that first.

For a finite family `T`, four predicates `p1 .. p4` ("`x k` occupied in `S'`") and a weight `w`:
`sum_T (flag) * w = sum_T w + (X - 1) * (sum_T [p1] w + sum_T [~p1 and p2] w + sum_T [~p1,~p2,p3] w + sum_T [~p1,~p2,~p3,p4] w)`,
where the flag is `1` if no `p k` holds and `X` otherwise.  Each sum on the right is a pure gas sum (restricted to its event).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical

theorem flag_first_occ_sum {α : Type*} (T : Finset α) (p1 p2 p3 p4 : α → Prop) (X : ℝ) (w : α → ℝ) :
    ∑ s ∈ T, (if (¬ p1 s ∧ ¬ p2 s ∧ ¬ p3 s ∧ ¬ p4 s) then (1 : ℝ) else X) * w s
      = ∑ s ∈ T, w s + (X - 1) *
        (∑ s ∈ T with p1 s, w s + ∑ s ∈ T with (¬ p1 s ∧ p2 s), w s
          + ∑ s ∈ T with (¬ p1 s ∧ ¬ p2 s ∧ p3 s), w s + ∑ s ∈ T with (¬ p1 s ∧ ¬ p2 s ∧ ¬ p3 s ∧ p4 s), w s) := by
  have key : ∀ s ∈ T, (if (¬ p1 s ∧ ¬ p2 s ∧ ¬ p3 s ∧ ¬ p4 s) then (1 : ℝ) else X) * w s
      = w s + (X - 1) * ((if p1 s then w s else 0) + (if (¬ p1 s ∧ p2 s) then w s else 0)
          + (if (¬ p1 s ∧ ¬ p2 s ∧ p3 s) then w s else 0) + (if (¬ p1 s ∧ ¬ p2 s ∧ ¬ p3 s ∧ p4 s) then w s else 0)) := by
    intro s _
    have h := first_occ_four (p1 s) (p2 s) (p3 s) (p4 s) X
    by_cases h1 : p1 s
    · simp [h1]; ring
    · by_cases h2 : p2 s
      · simp [h1, h2]; ring
      · by_cases h3 : p3 s
        · simp [h1, h2, h3]; ring
        · by_cases h4 : p4 s
          · simp [h1, h2, h3, h4]; ring
          · simp [h1, h2, h3, h4]
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_add_distrib, Finset.sum_filter]

#print axioms flag_first_occ_sum
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
