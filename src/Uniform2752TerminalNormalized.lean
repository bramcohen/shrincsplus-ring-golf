import Uniform2752TerminalFactors
import Uniform2754ChainRadiusProofJointShiftLightSixRun

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths Paired Paired.Duty.RefinedGate
namespace Reuse.Later.Six
set_option autoImplicit false
set_option maxHeartbeats 1200000

def cleanLine (u b q k y : ℕ) (F : CountFee) (h : Bool) (n : ℕ) :=
  if k+n ≤ q then
    4096^(q-n) * (16*radix b)^(q-(k+n)) *
      sumTo (fun e => triangle (peakFactors (q-k) y) e (n-e) *
        dot u b k n e h true F) (n+1)
  else 0

theorem normalized_word (u b q k y n e : ℕ) (hy : y ≤ q-k)
    (hn : n ≤ q) (he : e ≤ n) :
    incomingWord u b q (peakWindow q k y) (lane q n e) =
      (den u b / 4096)^n * triangle (peakFactors (q-k) y) e (n-e) := by
  unfold incomingWord lane
  rw [arrivalRead, peak_weighted, weighted_coeff q (den u b / 4096) (peakFactors (q-k) y) (by
    rw [peakFactors_length _ _ hy]
    exact Nat.sub_le _ _) e (n-e) (he.trans hn), Nat.add_sub_of_le he]

theorem normalized_scale (u b q n : ℕ) (hn : n ≤ q) :
    (den u b)^(q-n) * (den u b / 4096)^n =
      4096^(q-n) * (den u b / 4096)^q := by
  let d := den u b / 4096
  have hd : den u b = 4096*d := by
    unfold d den
    split_ifs <;> omega
  change (den u b)^(q-n) * d^n = 4096^(q-n) * d^q
  rw [hd, mul_pow, mul_assoc, ← pow_add, Nat.sub_add_cancel hn]

theorem normalized_line (u b q k y : ℕ) (F : CountFee) (h : Bool)
    (n : ℕ) (hy : y ≤ q-k) :
    lineCost u b q (peakWindow q k y) h true
      (incomingWord u b q (peakWindow q k y)) F n =
      (den u b / 4096)^q * cleanLine u b q k y F h n := by
  have hk : (peakWindow q k y).k = k := rfl
  have hx : (peakWindow q k y).x = 0 := rfl
  simp only [lineCost, cleanLine, hk, hx, Nat.add_zero]
  by_cases live : k+n ≤ q
  · have hn : n ≤ q := by omega
    simp only [if_pos live, sumTo_eq, mul_sum]
    refine sum_congr rfl fun e he => ?_
    rw [normalized_word u b q k y n e hy hn (Nat.le_of_lt_succ (mem_range.mp he))]
    have hs := normalized_scale u b q n hn
    exact (show ∀ a b c d x y z : ℕ, a*c = d*b →
        a*x*(c*y*z) = b*(d*x*(y*z)) from by
      intro a b c d x y z h
      calc
        _ = a*c*(x*y*z) := by ring
        _ = _ := by rw [h]; ring) _ _ _ _ _ _ _ hs
  · simp only [if_neg live, mul_zero]

theorem normalized_run (u b q k y : ℕ) (F : CountFee) (h : Bool)
    (hy : y ≤ q-k) :
    countRun u b q F h (peakWindow q k y) =
      (den u b / 4096)^q * sumTo (cleanLine u b q k y F h) (q+1) := by
  simp only [countRun, sumTo_eq, mul_sum]
  exact sum_congr rfl fun n _ => normalized_line u b q k y F h n hy

#print axioms normalized_word
#print axioms normalized_scale
#print axioms normalized_line
#print axioms normalized_run

end Reuse.Later.Six
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
