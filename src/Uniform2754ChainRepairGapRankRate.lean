import Uniform2754ChainRepairGapRankCeiling
import Uniform2754ChainRepairGapRankOverlap

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Grouped.Rank
open Finset
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
set_option maxHeartbeats 1800000

noncomputable section

theorem unit_rate (j i : ℕ) (hj : j ≤ 11) :
    1 / (2:ℚ)^(min 11 (11+i-j)) = (weight j i : ℚ)/2048 := by
  have e : (2:ℚ)^(j-i)*(2:ℚ)^(min 11 (11+i-j)) = 2048 := by
    rw [← pow_add,show j-i+min 11 (11+i-j) = 11 by omega]
    norm_num
  rw [div_eq_div_iff (by positivity) (by positivity),one_mul]
  simpa [weight] using e.symm

theorem at_site (a : Shape) (u : Spot) (hj : u.1 ≤ 11)
    (b : ℕ) (i : ℕ) (x : ℤ) :
    max (SheetMass.slotRate a.y u (i,x) - (b:ℚ)/2048) 0 =
    if canFollow a.y u.2 u.1 (i,x) then ((↑(weight u.1 i-b):ℚ)/2048) else 0 := by
  unfold SheetMass.slotRate following
  by_cases h : canFollow a.y u.2 u.1 (i,x)
  · rw [if_pos h,if_pos h,unit_rate _ _ hj]
    by_cases e : b ≤ weight u.1 i
    · rw [Nat.cast_sub e,sub_div,max_eq_left]
      exact sub_nonneg.mpr (div_le_div_of_nonneg_right (by exact_mod_cast e) (by norm_num))
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge e),Nat.cast_zero,zero_div,max_eq_right]
    exact sub_nonpos.mpr (div_le_div_of_nonneg_right (by exact_mod_cast le_of_not_ge e) (by norm_num))
  rw [if_neg h,if_neg h,max_eq_right]
  exact sub_nonpos.mpr (by positivity)

theorem surplus_eq (a : Shape) (u : Spot) (hj : u.1 ≤ 11) (b : ℕ) :
    excess a u ((b:ℚ)/2048) =
      (surplus (fun i => (layer a u i).card) u.1 a.h 0 b : ℚ) / 2048 := by
  have dis : (↑(range a.h) : Set ℕ).PairwiseDisjoint
      (fun i => (Icc 0 (a.g*size i)).image fun x => (i,x)) := by
    intro i _ j _ ne
    rw [Function.onFun,disjoint_left]
    intro z h k
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    obtain ⟨y,_,e⟩ := mem_image.mp k
    exact ne (congrArg Prod.fst e.symm)
  rw [excess,slotsHere,sum_biUnion dis,surplus,Nat.cast_sum,sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_image (by intro x _ y _ e; exact congrArg Prod.snd e)]
  simp only [at_site a u hj,zero_add,← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_mul,layer]
  ring

#print axioms surplus_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Grouped.Rank
