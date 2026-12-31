import Uniform2754ChainRadiusProofJointShiftLightSixRun
import Uniform2752TerminalPoly

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Paired Paired.Duty.RefinedGate
namespace Reuse.Later.Six
set_option autoImplicit false
set_option maxHeartbeats 950000

theorem three_hs (u b : ℕ) (hu : 2 ≤ u) :
    num u b ≤ 2 * (den u b / 4096) := by
  unfold num den
  repeat' split
  all_goals omega

private theorem run_below (u b q : ℕ) (F : CountFee) (h : Bool) (w v : Window)
    (same : v.k = w.k) (free : v.x = 0)
    (le : Below (arrivalPoly w u b q) (arrivalPoly v u b q)) :
    countRun u b q F h w ≤ countRun u b q F h v := by
  have coeff (r : ℕ) : incomingWord u b q w r ≤ incomingWord u b q v r := by
    unfold incomingWord
    rw [arrivalRead, arrivalRead]
    exact le.coeff_le r
  unfold countRun
  rw [sumTo_eq, sumTo_eq]
  refine sum_le_sum fun n _ => ?_
  unfold lineCost
  rw [same, free]
  by_cases active : w.k + w.x + n ≤ q
  · rw [if_pos active, if_pos (show w.k + 0 + n ≤ q by omega)]
    refine Nat.mul_le_mul_left _ ?_
    rw [sumTo_eq, sumTo_eq]
    exact sum_le_sum fun e _ => Nat.mul_le_mul_right _ (coeff (lane q n e))
  · rw [if_neg active]
    exact Nat.zero_le _

theorem tagged_three (u b q : ℕ) (F G : CountFee)
    (hs : num u b ≤ 2 * (den u b / 4096)) :
    TaggedCount u b q F G ↔
      ∀ k ≤ q, ∀ y ≤ min 2 (q-k), ∀ h,
        countRun u b q F h (peakWindow q k y) ≤ G h k := by
  constructor
  · intro ok k hk y hy h
    have small (n : ℕ) : peakTag n < 4 := by unfold peakTag; split <;> decide
    have empty (n : ℕ) (hn : n = 0) : peakTag n = 0 := by simp [peakTag, hn]
    exact ok ⟨k, by omega⟩ ⟨0, by omega⟩ ⟨y, by omega⟩ ⟨q-k-y, by omega⟩
      (show k+0+y+(q-k-y) ≤ q by omega)
      ⟨peakTag y, small y⟩ ⟨peakTag (q-k-y), small _⟩ h (empty y) (empty _)
  · intro ok k x y z fit ty tz h ey ez
    have le := three_poly u b q k.val x.val y.val z.val ty.val tz.val hs fit ty.isLt tz.isLt ey ez
    exact (run_below u b q F h ⟨k,x,y,z,0,ty,tz⟩
      (peakWindow q k (min y.val 2)) rfl rfl le).trans
      (ok k.val (by omega) (min y.val 2) (by omega) h)

#print axioms three_hs
#print axioms run_below
#print axioms tagged_three
end Reuse.Later.Six
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.RefinedGate
open Polynomial
set_option autoImplicit false

theorem age_shorten (Z : ℕ → Polynomial ℕ) (Y : Polynomial ℕ)
    (h1 : Below (Z 1) Y) (h2 : Below (Z 2) Y) (h4 : Below (Z 4) Y) (j : ℕ) :
    Below (bestAge Z (j+1)) (Y * bestAge Z j) := by
  match j with
  | 0 =>
    rw [age_one, age_zero, mul_one]
    exact h4
  | 1 =>
    rw [age_many Z 0, age_one, pow_zero, one_mul]
    exact h2.mul (Below.refl _)
  | n+2 =>
    rw [age_many Z (n+1), age_many Z n, pow_succ, mul_comm (Z 1 ^ n), mul_assoc]
    exact h1.mul (Below.refl _)

theorem zero_to_one (u b q k : ℕ) (hk : k < q) :
    Below (arrivalPoly (peakWindow q k 0) u b q)
      (arrivalPoly (peakWindow q k 1) u b q) := by
  rw [arrival_peak, arrival_peak, age_zero, one_mul, age_one, Nat.sub_zero]
  have h := age_shorten (ageRate u b q 3) (ageRate u b q 2 4)
    (by apply rates_mono <;> norm_num [rateUnit, enter] <;> omega)
    (by apply rates_mono <;> norm_num [rateUnit, enter] <;> omega)
    (by apply rates_mono <;> norm_num [rateUnit, enter] <;> omega) (q-k-1)
  rw [show q-k-1+1 = q-k by omega] at h
  exact h

#print axioms age_shorten
#print axioms zero_to_one
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.RefinedGate

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Paired Paired.Duty.RefinedGate
namespace Reuse.Later.Six
set_option autoImplicit false
set_option maxHeartbeats 950000

theorem tagged_two (u b q : ℕ) (F G : CountFee)
    (hs : num u b ≤ 2 * (den u b / 4096)) :
    TaggedCount u b q F G ↔ ∀ k ≤ q, ∀ h,
      max (countRun u b q F h (peakWindow q k (min 1 (q-k))))
          (countRun u b q F h (peakWindow q k (min 2 (q-k)))) ≤ G h k := by
  rw [tagged_three u b q F G hs]
  constructor
  · intro ok k hk h
    exact max_le (ok k hk (min 1 (q-k)) (by omega) h) (ok k hk _ le_rfl h)
  · intro ok k hk y hy h
    obtain ⟨lo, hi⟩ := max_le_iff.mp (ok k hk h)
    by_cases h1 : y = min 1 (q-k)
    · rw [h1]
      exact lo
    by_cases h2 : y = min 2 (q-k)
    · rw [h2]
      exact hi
    have lt : k < q := by omega
    rw [show min 1 (q-k) = 1 by omega] at lo
    rw [show y = 0 by omega]
    exact (run_below u b q F h (peakWindow q k 0) (peakWindow q k 1)
      rfl rfl (zero_to_one u b q k lt)).trans lo

#print axioms tagged_two
end Reuse.Later.Six
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
