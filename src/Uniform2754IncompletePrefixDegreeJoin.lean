import Uniform2754IncompletePrefixDegreeReplay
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
namespace Stem.Layout

theorem degreeJoin (m : ℕ) (B : Spot → ℚ) (hb : ∀ z, 0 ≤ B z) (f g : ℕ → ℚ)
    (V : Finset (List Spot)) (bound : ∀ i, ∑ v ∈ V, levelTrail m B f v i ≤ g i)
    (u : List Spot) (i : ℕ) :
    ∑ v ∈ V, levelTrail m B f (u++v) i ≤ levelTrail m B g u i := by
  induction u generalizing i with
  | nil => simpa [levelTrail,degreeTrail] using bound i
  | cons z u ih =>
    by_cases h : m ≤ z.1
    · simp only [List.cons_append,levelCons,h,if_true,sum_add_distrib,←mul_sum]
      exact add_le_add (ih _) (mul_le_mul_of_nonneg_left (ih _) (hb z))
    simp [levelCons,h]

#print axioms degreeJoin
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
