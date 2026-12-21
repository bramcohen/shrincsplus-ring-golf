import Uniform2754ChainRepairGapRankRate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Grouped.Rank
open Finset
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
set_option maxHeartbeats 1800000

noncomputable section

def counts (a : Shape) (u : Spot) := count a.y u.2 a.g u.1

def threshold (a : Shape) (k : ℕ) (u : Spot) :=
  ((dual (counts a u) u.1 a.h 0 k).choose : ℚ) / 2048

theorem threshold_nn (a : Shape) (k : ℕ) (u : Spot) : 0 ≤ threshold a k u := by
  unfold threshold
  positivity

theorem rank_bound (a : Shape) (u : Spot) (hj : u.1 ≤ 11)
    (small : ∀ i < a.h, a.g*size i < 2049) (k : ℕ) :
    ceiling a (threshold a) k u ≤ (bill (counts a u) u.1 a.h 0 k : ℚ)/2048 := by
  let b := (dual (counts a u) u.1 a.h 0 k).choose
  have spec := (dual (counts a u) u.1 a.h 0 k).choose_spec
  have eq : k*b + surplus (counts a u) u.1 a.h 0 b = bill (counts a u) u.1 a.h 0 k :=
    spec.2.2
  have bd : 1 ≤ b := spec.1
  have le : surplus (fun i => (layer a u i).card) u.1 a.h 0 b ≤
      surplus (counts a u) u.1 a.h 0 b := by
    unfold surplus
    refine sum_le_sum fun i hi => ?_
    simp only [zero_add]
    by_cases h : i < u.1
    · exact Nat.mul_le_mul_right _ (layer_le a u h (small i (mem_range.mp hi)))
    rw [show weight u.1 i = 1 by simp [weight,Nat.sub_eq_zero_of_le (le_of_not_gt h)],
      Nat.sub_eq_zero_of_le bd,mul_zero,mul_zero]
  change (k:ℚ)*(b/2048) + excess a u ((b:ℚ)/2048) ≤ _
  rw [surplus_eq a u hj b,← eq,Nat.cast_add,Nat.cast_mul,add_div,mul_div_assoc]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (by exact_mod_cast le) (by norm_num))

#print axioms rank_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Grouped.Rank
