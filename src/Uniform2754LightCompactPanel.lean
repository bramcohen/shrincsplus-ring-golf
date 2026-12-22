import Uniform2754LightShortProduct

/-! UNTESTED. For x > 12 even a narrow back selects the large
front. For D ≤ 12 a narrow back selects only the small front.
Only x ≤ 12 < D needs a second narrow coefficient. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
open Reuse WideFinal
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

namespace FeeArrays

theorem coefficient_large (F : Side) (D x i : ℕ) (wide : Bool)
    (h : wide = true ∨ 12 < x) :
    coefficient F D x i wide false = 0 ∧
    coefficient F D x i wide true = shortCoeff (F true) D x i := by
  have big (r : ℕ) : (decide (12 < r+x) || wide) = true := by
    rcases h with h | h
    · simp [h]
    · simp [show 12 < r+x by omega]
  simp only [coefficient, shortCoeff, loopEq]
  constructor
  · refine sum_eq_zero fun r _ => ?_
    simp [coefficientTerm, big]
  · refine sum_congr rfl fun r _ => ?_
    simp [coefficientTerm, big]

abbrev Triangle := ℕ → ℕ → ℕ

def compactPanel (D : ℕ) (small cross large : Triangle) : Coefficients :=
  fun x i wide side =>
    if wide = true ∨ 12 < x then (if side then large x i else 0)
    else if side then (if D ≤ 12 then 0 else cross x i) else small x i

theorem compactPanel_agrees (F : Side) (D : ℕ) (small cross large : Triangle)
    (hl : ∀ x ≤ D, ∀ i ≤ x, large x i = shortCoeff (F true) D x i)
    (hs : ∀ x ≤ D, x ≤ 12 → ∀ i ≤ x, small x i = coefficient F D x i false false)
    (hc : 12 < D → ∀ x ≤ 12, ∀ i ≤ x, cross x i = coefficient F D x i false true) :
    Agrees (compactPanel D small cross large) F D := by
  intro x hx i hi wide side
  unfold compactPanel
  by_cases h : wide = true ∨ 12 < x
  · obtain ⟨zero, full⟩ := coefficient_large F D x i wide h
    rw [if_pos h]
    cases side <;> simp [zero, full, hl x hx i hi]
  · rw [if_neg h]
    have hw : wide = false := by
      cases wide
      · rfl
      · exact (h (Or.inl rfl)).elim
    subst wide
    have le : x ≤ 12 := le_of_not_gt (fun ht => h (Or.inr ht))
    cases side
    · exact hs x hx le i hi
    · by_cases hd : D ≤ 12
      · simp [hd, (coefficient_small F D x i hd hx).2]
      · simpa [hd] using hc (by omega) x le i hi

#print axioms compactPanel_agrees
end FeeArrays
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
