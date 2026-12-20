import Uniform2754IncompletePrefixFlagReplay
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

theorem flagJoin (F G : Spot → ℚ) (hF : ∀ z, 0 ≤ F z) (hG : ∀ z, 0 ≤ G z)
    (f g : Flags → ℚ) (V : Finset (List Spot))
    (bound : ∀ i, ∑ v ∈ V, flagTrail F G f v i ≤ g i)
    (u : List Spot) (i : Flags) :
    ∑ v ∈ V, flagTrail F G f (u++v) i ≤ flagTrail F G g u i := by
  induction u generalizing i with
  | nil => exact bound i
  | cons z u ih =>
    simp only [List.cons_append,flagTrail,sum_add_distrib,←mul_sum]
    refine add_le_add (mul_le_mul_of_nonneg_left (ih _) (hF z)) ?_
    by_cases used : edgeFlag z ∈ i
    · simp [used]
    simp only [used,if_false,←mul_sum]
    exact mul_le_mul_of_nonneg_left (ih _) (hG z)

#print axioms flagJoin
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
