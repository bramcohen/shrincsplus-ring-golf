import Uniform2754LightLiveEnds
import Uniform2754LightScanPeak

/-! UNTESTED. Fit one tail or root field by the maximum over its admissible
windows. The two decoded labels determine the lower bounds on y and z. -/
namespace Uniform2754.LightPriceDigits
open Uniform2754.LightBillFold Uniform2754.LightCountBill
open Uniform2754.LightLiveFit (need le_need_mul maxTo le_maxTo scanPeak scanPeak_eq)

variable (D R q scale k x : Nat) (p prev : Nat → Nat → Nat) (T : Counts)
  (K : Bool → Lanes) (h : Bool) (t : Nat)

def slicePeak (D R q scale k x : Nat) (p prev : Nat → Nat → Nat) (T : Counts)
    (K : Bool → Lanes) (h : Bool) (t : Nat) :=
  maxTo (fun y =>
    if y < tagFloor (t/4%4) then 0 else
    scanPeak (fun z => decide (z < tagFloor (t%4)))
      (fun z => liveScale q scale k x y z p h)
      (fun z => 999 * livePass D R q k x y (t/16) (t/4%4) prev (T y z (t/4%4) (t%4)) (K h))
      (q-k-x-y+1)) (q-k-x+1)

theorem liveSlice_of_peak (cap : Nat)
    (bound : slicePeak D R q scale k x p prev T K h t ≤ cap) :
    liveSlice D R q scale k x p prev T K h t cap = true := by
  apply (liveSlice_iff ..).mpr
  intro y hy ly z hz lz
  unfold slicePeak at bound
  have rowY := Nat.le_trans (le_maxTo _ y _ (Nat.lt_succ_of_le ly)) bound
  rw [if_neg (Nat.not_lt.mpr hy)] at rowY
  simp only [scanPeak_eq, decide_eq_true_eq] at rowY
  have bz := Nat.le_trans (le_maxTo _ z _ (Nat.lt_succ_of_le lz)) rowY
  rw [if_neg (Nat.not_lt.mpr hz)] at bz
  simp only [liveCheck, decide_eq_true_eq]
  by_cases zero : liveScale q scale k x y z p h = 0
  · exact Or.inl zero
  · exact Or.inr (Nat.le_trans (le_need_mul _ _ zero) (Nat.mul_le_mul_right _ bz))

#print axioms liveSlice_of_peak
end Uniform2754.LightPriceDigits
