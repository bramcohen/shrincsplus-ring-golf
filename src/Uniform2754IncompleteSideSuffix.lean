import Uniform2754IncompletePrefixSideReplay
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.Layout

namespace Backward
variable (D : Cover.Band Spot) (tiles : Finset Spot) (g stop : ℤ) (p : Spot → ℚ)
  (V : ℤ → ℤ → ℚ)

/-- V r a covers trails after endpoint r whose next tile starts at or after a. -/
structure Table : Prop where
  price : ∀ z ∈ tiles, 0 ≤ p z
  nonneg : ∀ r a, 0 ≤ r → r ≤ stop → 0 ≤ a → 0 ≤ V r a
  last : ∀ a, 0 ≤ a → 1 ≤ V stop a
  step : ∀ r a, 0 ≤ r → r < stop → 0 ≤ a → a ≤ r+g →
    (∑ z ∈ tiles.filter (fun z => D.allowed z ∧ r < D.right z ∧ D.right z ≤ stop ∧
        D.left z = a), p z * V (D.right z) (r+g+1)) + V r (a+1) ≤ V r a

theorem tailBound (T : Table D tiles g stop p V) (r : ℤ) (hr : 0 ≤ r) (lt : r < stop)
    (n : ℕ) (a : ℤ) (ha : 0 ≤ a) (depth : r+g < a+n) :
    (∑ z ∈ tiles.filter (fun z => (D.side stop).reaches g r z ∧ a ≤ D.left z),
      p z * V (D.right z) (r+g+1)) ≤ V r a := by
  induction n generalizing a with
  | zero =>
    rw [sum_eq_zero]
    · exact T.nonneg _ _ hr lt.le ha
    intro z hz
    obtain ⟨_,⟨_,h,_⟩,e⟩ := mem_filter.mp hz
    change D.left z ≤ r+g at h
    omega
  | succ n ih =>
    by_cases limit : a ≤ r+g
    · rw [←sum_filter_add_sum_filter_not _ (fun z => D.left z = a)]
      have first : ((tiles.filter (fun z => (D.side stop).reaches g r z ∧ a ≤ D.left z)).filter
          (fun z => D.left z = a)) = tiles.filter (fun z => D.allowed z ∧ r < D.right z ∧
          D.right z ≤ stop ∧ D.left z = a) := by
        ext z
        simp only [mem_filter,Cover.Band.reaches,Cover.Band.side]
        grind
      have rest : ((tiles.filter (fun z => (D.side stop).reaches g r z ∧ a ≤ D.left z)).filter
          (fun z => ¬ D.left z = a)) = tiles.filter (fun z =>
            (D.side stop).reaches g r z ∧ a+1 ≤ D.left z) := by
        ext z
        simp only [mem_filter]
        grind
      rw [first,rest]
      exact le_trans (add_le_add le_rfl (ih (a+1) (by omega) (by omega)))
        (T.step r a hr lt ha limit)
    exact ih a ha (by omega)

#print axioms tailBound
end Backward
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
