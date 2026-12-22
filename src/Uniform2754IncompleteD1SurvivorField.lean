import Uniform2754IncompleteD1SurvivorWord

namespace Uniform2754.D1.Fresh
open Finset
open Uniform2754.SideEval.Wide (digit)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

open Uniform2754.SideEval.Wide (digitHigh digitVec vecDigit Below shiftDigit)

theorem survivorField {w n k b x : ℕ} (pad : k+b ≤ w) (src : Below w (2^b) x)
    (j i : ℕ) (hi : i < n) :
    digit w (j*n+i) (survivorWord w n k x) =
      if j < k then k.choose j * digit w i x else 0 := by
  rw [(survivorRead pad src _).1]
  have off (l : ℕ) (ne : l ≠ j) :
      k.choose l * digit w (j*n+i) ((x % 2^(n*w)) <<< ((l*n)*w)) = 0 := by
    rw [shiftDigit]
    rcases lt_or_gt_of_ne ne with lt|gt
    · have h := Nat.mul_le_mul_right n (show l+1 ≤ j from lt)
      rw [Nat.succ_mul] at h
      rw [if_pos (by omega),digitHigh (Nat.mod_lt _ (by positivity)) (by omega),mul_zero]
    have h := Nat.mul_le_mul_right n (show j+1 ≤ l from gt)
    rw [Nat.succ_mul] at h
    rw [if_neg (by omega),mul_zero]
  by_cases lt : j < k
  · rw [if_pos lt,sum_eq_single_of_mem j (mem_range.mpr lt) (fun l _ ne => off l ne),
      shiftDigit,if_pos (by omega),Nat.add_sub_cancel_left,←vecDigit]
    rw [digitVec (fun t _ => (src t).trans_le (Nat.pow_le_pow_right (by decide) (by omega : b ≤ w))) hi]
  rw [if_neg lt]
  exact sum_eq_zero fun l hl => off l (by have := mem_range.mp hl; omega)

#print axioms survivorField
end Uniform2754.D1.Fresh
