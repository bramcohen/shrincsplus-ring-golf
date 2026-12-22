import Uniform2754LightLiveEnds
import Uniform2754LightLiveLastFit

/-! UNTESTED. Fit one tail or root field by the maximum over its admissible
windows. The two decoded labels determine the lower bounds on y and z. -/
namespace Uniform2754.LightPriceDigits
open Uniform2754.LightBillFold Uniform2754.LightCountBill
open Uniform2754.LightLiveFit (need le_need_mul)

def peakTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => max (peakTo f n) (f n)

theorem le_peakTo (f : Nat → Nat) (i n : Nat) (hi : i < n) : f i ≤ peakTo f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [peakTo]
    by_cases lt : i < n
    · exact Nat.le_trans (ih lt) (Nat.le_max_left _ _)
    · have eq : i = n := by omega
      rw [eq]
      exact Nat.le_max_right _ _

variable (D R q scale k x : Nat) (p prev : Nat → Nat → Nat) (T : Counts)
  (K : Bool → Lanes) (h : Bool) (t : Nat)

def slicePeak (D R q scale k x : Nat) (p prev : Nat → Nat → Nat) (T : Counts)
    (K : Bool → Lanes) (h : Bool) (t : Nat) :=
  peakTo (fun y =>
    if y < tagFloor (t/4%4) then 0 else
    peakTo (fun z =>
      if z < tagFloor (t%4) then 0 else
      need (liveScale q scale k x y z p h)
        (999 * livePass D R q k x y (t/16) (t/4%4) prev (T y z (t/4%4) (t%4)) (K h)))
      (q-k-x-y+1)) (q-k-x+1)

theorem liveSlice_of_peak (cap : Nat)
    (bound : slicePeak D R q scale k x p prev T K h t ≤ cap) :
    liveSlice D R q scale k x p prev T K h t cap = true := by
  apply (liveSlice_iff ..).mpr
  intro y hy ly z hz lz
  unfold slicePeak at bound
  have rowY := Nat.le_trans (le_peakTo _ y _ (Nat.lt_succ_of_le ly)) bound
  rw [if_neg (Nat.not_lt.mpr hy)] at rowY
  have bz := Nat.le_trans (le_peakTo _ z _ (Nat.lt_succ_of_le lz)) rowY
  rw [if_neg (Nat.not_lt.mpr hz)] at bz
  simp only [liveCheck, decide_eq_true_eq]
  by_cases zero : liveScale q scale k x y z p h = 0
  · exact Or.inl zero
  · exact Or.inr (Nat.le_trans (le_need_mul _ _ zero) (Nat.mul_le_mul_right _ bz))

#print axioms liveSlice_of_peak
end Uniform2754.LightPriceDigits
