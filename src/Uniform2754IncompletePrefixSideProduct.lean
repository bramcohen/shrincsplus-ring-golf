import Uniform2754IncompletePrefixUnionBound
import Uniform2754IncompletePrefixRoutePairs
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

def leftSide (L n : ℕ) (y : ℤ) :=
  routes (intervals.side y) (slotsHere 1 11) ((L:ℤ)-1) y n (-1) 0

def rightSide (L n : ℕ) (y : ℤ) :=
  routes ((intervals.flip 2048).side (2048-y-L)) (slotsHere 1 11) L (2048-y-L) n (-1) 0

theorem sideProduct (q L : ℕ) (y : ℤ) (price : List Spot × List Spot → ℚ)
    (nn : ∀ ab, 0 ≤ price ab) (a b : List Spot → ℚ)
    (ha : ∀ u, 0 ≤ a u) (hb : ∀ u, 0 ≤ b u) {A B : ℚ} (pos : 0 ≤ B)
    (left : ∑ u ∈ leftSide L (q+2) y, a u ≤ A)
    (right : ∀ n ≤ q+2, ∑ v ∈ rightSide L n y, b v ≤ B)
    (cap : ∀ u ∈ leftSide L (q+2) y, ∀ v ∈ rightSide L (q+2-u.length) y,
      (u++v).Nodup → price (u,v) ≤ a u * b v) :
    ∑ ab ∈ routePairs q L y, price ab ≤ A * B := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right left pos)
  rw [sum_mul,routePairs]
  refine (unionBound _ _ nn).trans (sum_le_sum fun u hu => ?_)
  refine (imageBound _ _ nn).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (right _ (Nat.sub_le (q+2) u.length)) (ha u))
  rw [mul_sum]
  refine le_trans (sum_le_sum fun v hv => cap u hu v (mem_filter.mp hv).1 (mem_filter.mp hv).2) ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun v _ _ => mul_nonneg (ha u) (hb v)

#print axioms sideProduct
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
