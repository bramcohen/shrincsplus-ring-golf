import Uniform2754IncompleteD1BlockDigit
import Uniform2754IncompleteD1LaneSum

namespace Uniform2754.D1.Fresh
open Finset
open Uniform2754.SideEval.Wide (digit)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

open Uniform2754.SideEval.Wide (Below digitHigh weightedLaneSum)

def shiftDot (w t n x : ℕ) (p : ℕ → ℕ) :=
  foldNat (fun i => p i * ((x >>> (i*t*w)) % (1 <<< (t*w)))) n

theorem shiftDotEq {w t n x b limit : ℕ} (p : ℕ → ℕ)
    (fields : Below w (2^b) x) (cap : n * (limit * 2^b) < 2^w)
    (bounded : ∀ i < n, p i ≤ limit) (d : ℕ) (hd : d < t) :
    digit w d (shiftDot w t n x p) =
      ∑ i ∈ range n, p i * digit w (i*t+d) x := by
  have room (j : ℕ) :
      (∑ i ∈ range n, p i * digit w j (digit (t*w) i x)) < 2^w := by
    refine lt_of_le_of_lt ?_ cap
    apply le_trans (b := ∑ _i ∈ range n, limit * 2^b)
    · apply sum_le_sum
      intro i hi
      apply Nat.mul_le_mul (bounded i (mem_range.mp hi))
      by_cases h : j < t
      · rw [innerDigit h]
        exact (fields _).le
      rw [digitHigh (by exact Nat.mod_lt _ (by positivity) : digit (t*w) i x < 2^(t*w)) (by omega)]
      exact Nat.zero_le _
    rw [sum_const,card_range,smul_eq_mul]
  have eq (i : ℕ) : ((x >>> (i*t*w)) % (1 <<< (t*w))) = digit (t*w) i x := by
    rw [Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,one_mul,Nat.mul_assoc,digit]
  simp only [shiftDot,foldNatSum,eq]
  rw [weightedLaneSum _ _ _ w room]
  simp only [innerDigit hd]

#print axioms shiftDotEq
end Uniform2754.D1.Fresh
