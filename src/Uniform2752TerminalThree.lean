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
