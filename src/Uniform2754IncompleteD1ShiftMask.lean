import Uniform2754IncompleteD1StripeMask

namespace Uniform2754.D1.Fresh
open Finset
open Uniform2754.SideEval.Wide (digit)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

open Uniform2754.SideEval.Wide (ones vecDigit digitVec laneMask shiftDigit same)

/-- Use a common unshifted selector for every busy count. -/
def shiftMask (w t n h j : ℕ) :=
  let base := stripeMask w t 1 (fun i => i.testBit j)
  ones (t*w) n * ((base <<< (h*w)) % 2^(t*w))

theorem shiftMaskEq {w t : ℕ} (hw : 0 < w) (ht : 0 < t) (n h j : ℕ) :
    shiftMask w t n h j = stripeMask w t n (fun i => (i-h).testBit j) := by
  have room (i : ℕ) (_ : i < t) : (if i.testBit j then 2^w-1 else 0) < 2^w := by
    have : 0 < (2:ℕ)^w := by positivity
    split <;> omega
  have one : ones (t*w) 1 = 1 := by
    rw [Uniform2754.SideEval.Wide.onesEq _ _ (Nat.mul_pos ht hw)]
    simp [Uniform2754.SideEval.Wide.vec,Alias29.Radix.encode]
  rw [shiftMask,stripeLane,stripeLane,laneMask,laneMask,one,one_mul,←vecDigit]
  apply congrArg (ones (t*w) n * ·)
  apply same
  intro i hi
  rw [shiftDigit]
  split
  · exact digitVec room (by omega)
  next low =>
    rw [Nat.sub_eq_zero_of_le (by omega : i ≤ h)]
    simp

#print axioms shiftMaskEq
end Uniform2754.D1.Fresh
