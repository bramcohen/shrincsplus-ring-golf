import Uniform2754IncompletePrefixFlagBudget
import Uniform2754IncompletePrefixFlagJoin
import Uniform2754IncompletePrefixSideProduct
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

def rightFlags (q L : ℕ) (y : ℤ) (F G : Spot → ℚ) (f : Flags → ℚ) :=
  flagReplay ((intervals.flip 2048).side (2048-y-L)) (slotsHere 1 11) L (2048-y-L)
    F G f (q+2) (-1) 0

def bothFlags (q L : ℕ) (y : ℤ) (F G : Spot → ℚ) (f : Flags → ℚ) :=
  flagReplay (intervals.side y) (slotsHere 1 11) ((L:ℤ)-1) y
    F G (rightFlags q L y F G f) (q+2) (-1) 0 ∅

theorem flagSides (q L : ℕ) (y : ℤ) (F G : Spot → ℚ) (hF : ∀ z, 0 ≤ F z) (hG : ∀ z, 0 ≤ G z)
    (f : Flags → ℚ) (hf : ∀ i, 0 ≤ f i)
    (w : List Spot × List Spot → ℚ) (nn : ∀ ab, 0 ≤ w ab)
    (cap : ∀ u v, (u++v).Nodup → w (u,v) ≤ flagTrail F G f (u++v) ∅) :
    ∑ ab ∈ routePairs q L y, w ab ≤ bothFlags q L y F G f := by
  let g := rightFlags q L y F G f
  have hg (i) : 0 ≤ g i := flagReplayNN _ _ _ _ _ _ _ hF hG hf _ _ _ _
  have right (n : ℕ) (le : n ≤ q+2) (i : Flags) :
      ∑ v ∈ rightSide L n y, flagTrail F G f v i ≤ g i := by
    unfold rightSide
    exact (flagRoutes _ _ _ _ _ _ _ hF hG hf _ _ _ _).trans
      (flagReplayMono _ _ _ _ _ _ _ hF hG hf _ _ _ le)
  unfold bothFlags routePairs
  refine le_trans ?_ (flagRoutes _ _ _ _ F G g hF hG hg _ _ _ _)
  refine (unionBound _ _ nn).trans (sum_le_sum fun u _ => ?_)
  refine (imageBound _ _ nn).trans ?_
  refine le_trans ?_ (flagJoin F G hF hG f g _ (right _ (Nat.sub_le (q+2) u.length)) u ∅)
  refine (sum_le_sum fun v hv => cap u v (mem_filter.mp hv).2).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun v _ _ => flagTrailNN hF hG hf _ _

#print axioms flagSides
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
