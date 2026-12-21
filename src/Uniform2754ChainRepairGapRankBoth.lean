import Uniform2754ChainRepairGapRankBound
import Uniform2754ChainRepairGapRankFlip
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Grouped.Rank
open Finset
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
set_option maxHeartbeats 1800000

noncomputable section

def opposite (a : Shape) (k : ℕ) (u : Spot) := threshold (reflect a) k (mirror u)

theorem rank_opposite (a : Shape) (u : Spot) (hj : u.1 ≤ 11)
    (small : ∀ i < a.h, a.g*size i < 2049) (k : ℕ) :
    ceiling a (opposite a) k u ≤
      (bill (counts (reflect a) (mirror u)) u.1 a.h 0 k : ℚ)/2048 := by
  refine le_trans ?_ (rank_bound (reflect a) (mirror u) hj small k)
  unfold ceiling opposite threshold
  apply add_le_add le_rfl
  rw [surplus_eq a u hj,surplus_eq (reflect a) (mirror u) hj]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by norm_num)
  exact sum_le_sum fun i _ => Nat.mul_le_mul_right _ (layer_flip a u (0+i) hj)

def prices (a : Shape) (xs : List Spot) (k : ℕ) (u : Spot) :=
  if u ∈ xs then threshold a k u else opposite a k u

theorem prices_nn (a : Shape) (xs : List Spot) (k : ℕ) (u : Spot) :
    0 ≤ prices a xs k u := by
  unfold prices opposite
  split <;> exact threshold_nn _ _ _

#print axioms rank_opposite
#print axioms prices_nn
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Grouped.Rank
