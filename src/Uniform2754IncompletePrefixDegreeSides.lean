import Uniform2754IncompletePrefixDegreeBudget
import Uniform2754IncompletePrefixDegreeJoin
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

def rightDegrees (m q L : ℕ) (y : ℤ) (B : Spot → ℚ) (f : ℕ → ℚ) :=
  degreeReplay ((intervals.flip 2048).side (2048-y-L)) (slotsHere 1 11) L (2048-y-L)
    m B f (q+2) (-1) 0

def bothDegrees (m q L : ℕ) (y : ℤ) (B : Spot → ℚ) (f : ℕ → ℚ) :=
  degreeReplay (intervals.side y) (slotsHere 1 11) ((L:ℤ)-1) y
    m B (rightDegrees m q L y B f) (q+2) (-1) 0 0

theorem degreeSides (m q L : ℕ) (y : ℤ) (B : Spot → ℚ) (hb : ∀ z, 0 ≤ B z)
    (f : ℕ → ℚ) (hf : ∀ i, 0 ≤ f i)
    (w : List Spot × List Spot → ℚ) (nn : ∀ ab, 0 ≤ w ab)
    (cap : ∀ u v, (u++v).Nodup → w (u,v) ≤ levelTrail m B f (u++v) 0) :
    ∑ ab ∈ routePairs q L y, w ab ≤ bothDegrees m q L y B f := by
  let g := rightDegrees m q L y B f
  have hg (i) : 0 ≤ g i := degreeReplayNN _ _ _ _ _ _ _ hb hf _ _ _ _
  have right (n : ℕ) (le : n ≤ q+2) (i : ℕ) :
      ∑ v ∈ rightSide L n y, levelTrail m B f v i ≤ g i := by
    unfold rightSide
    exact (degreeRoutes _ _ _ _ _ _ _ hb hf _ _ _ _).trans
      (degreeReplayMono _ _ _ _ _ _ _ hb hf _ _ _ le)
  unfold bothDegrees routePairs
  refine le_trans ?_ (degreeRoutes _ _ _ _ m B g hb hg _ _ _ _)
  refine (unionBound _ _ nn).trans (sum_le_sum fun u _ => ?_)
  refine (imageBound _ _ nn).trans ?_
  refine le_trans ?_ (degreeJoin m B hb f g _ (right _ (Nat.sub_le (q+2) u.length)) u 0)
  refine (sum_le_sum fun v hv => cap u v (mem_filter.mp hv).2).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun v _ _ => levelNN m B f hb hf _ _

#print axioms degreeSides
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
