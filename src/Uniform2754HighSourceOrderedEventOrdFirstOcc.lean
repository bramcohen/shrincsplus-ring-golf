import Uniform2754HighSourceOrderedEventOrdChainCoord
/-!
First occupied site of a four-site window (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.  Imports OrdChainCoord only.

The once-only flag of the window `A_t = {x1, x2, x3, x4}` as a disjoint sum over the FIRST occupied site (form (b) of the upper side):
with `p k` = "`x k` is occupied in `S'`",
`(if no p then 1 else X) = 1 + (X - 1) * ([p1] + [~p1][p2] + [~p1][~p2][p3] + [~p1][~p2][~p3][p4])`.
Exactly one term of the bracket is `1` when some `x k` is occupied, and all are `0` when none is.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

/-- indicator of a proposition -/
noncomputable def firstInd (p : Prop) : ℝ := by classical exact if p then 1 else 0

theorem firstInd_true {p : Prop} (h : p) : firstInd p = 1 := by classical simp [firstInd, h]
theorem firstInd_false {p : Prop} (h : ¬ p) : firstInd p = 0 := by classical simp [firstInd, h]

theorem first_occ_four (p1 p2 p3 p4 : Prop) (X : ℝ) :
    (by classical exact if (¬ p1 ∧ ¬ p2 ∧ ¬ p3 ∧ ¬ p4) then (1 : ℝ) else X)
      = 1 + (X - 1) * (firstInd p1 + firstInd (¬ p1 ∧ p2) + firstInd (¬ p1 ∧ ¬ p2 ∧ p3) + firstInd (¬ p1 ∧ ¬ p2 ∧ ¬ p3 ∧ p4)) := by
  classical
  by_cases h1 : p1
  · simp [firstInd, h1]
  · by_cases h2 : p2
    · simp [firstInd, h1, h2]
    · by_cases h3 : p3
      · simp [firstInd, h1, h2, h3]
      · by_cases h4 : p4
        · simp [firstInd, h1, h2, h3, h4]
        · simp [firstInd, h1, h2, h3, h4]

/-- the four first-occupied events are pairwise exclusive: at most one indicator is `1` -/
theorem first_occ_four_sum_le_one (p1 p2 p3 p4 : Prop) :
    firstInd p1 + firstInd (¬ p1 ∧ p2) + firstInd (¬ p1 ∧ ¬ p2 ∧ p3) + firstInd (¬ p1 ∧ ¬ p2 ∧ ¬ p3 ∧ p4) ≤ 1 := by
  classical
  by_cases h1 : p1 <;> by_cases h2 : p2 <;> by_cases h3 : p3 <;> by_cases h4 : p4 <;> simp [firstInd, h1, h2, h3, h4]

#print axioms firstInd_true
#print axioms firstInd_false
#print axioms first_occ_four
#print axioms first_occ_four_sum_le_one
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource