import Mathlib.Data.Nat.Choose.Sum
import Uniform2754IncompleteD1RowCeiling

namespace Uniform2754.D1.Fresh
open Finset
open Uniform2754.SideEval.Wide (digit)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

open Uniform2754.SideEval.Wide (vecDigit vecBelow Below weightedLaneSum)

/-- Blocks of n fields encode strict survivor counts 0 through k-1. -/
def survivorWord (w n k x : ℕ) :=
  let B := 2^(n*w)
  ((B+1)^k - B^k) * (x % B)

theorem survivorPoly (k B : ℕ) :
    (B+1)^k = (∑ j ∈ range k, k.choose j * B^j) + B^k := by
  rw [add_pow,sum_range_succ]
  simp only [one_pow,mul_one,Nat.choose_self,Nat.cast_id,mul_comm]

theorem survivorSum (w n k x : ℕ) :
    survivorWord w n k x = ∑ j ∈ range k,
      k.choose j * ((x % 2^(n*w)) <<< ((j*n)*w)) := by
  simp only [survivorWord,survivorPoly k (2^(n*w)),Nat.add_sub_cancel,sum_mul]
  apply sum_congr rfl
  intro j _
  rw [Nat.shiftLeft_eq,Nat.mul_assoc j,Nat.mul_comm j (n*w),pow_mul 2 (n*w) j]
  ac_rfl

theorem survivorRead {w n k b x : ℕ} (pad : k+b ≤ w) (src : Below w (2^b) x)
    (d : ℕ) :
    digit w d (survivorWord w n k x) =
      ∑ j ∈ range k, k.choose j * digit w d ((x % 2^(n*w)) <<< ((j*n)*w)) ∧
    digit w d (survivorWord w n k x) < 2^(k+b) := by
  have trim : Below w (2^b) (x % 2^(n*w)) := by
    rw [←vecDigit]
    exact vecBelow (by omega) (fun i _ => src i)
  have cap (i : ℕ) :
      (∑ j ∈ range k, k.choose j * digit w i ((x % 2^(n*w)) <<< ((j*n)*w))) < 2^(k+b) := by
    have count : (∑ j ∈ range k, k.choose j) < 2^k := by
      have eq := survivorPoly k 1
      simp only [one_pow,mul_one,show (1:ℕ)+1=2 by rfl] at eq
      omega
    rw [pow_add]
    refine lt_of_le_of_lt ?_ (Nat.mul_lt_mul_of_pos_right count (by positivity : 0 < (2:ℕ)^b))
    rw [sum_mul]
    exact sum_le_sum fun j _ => Nat.mul_le_mul_left _ ((trim.shift (by positivity) (j*n)) i).le
  rw [survivorSum,weightedLaneSum (range k) (k.choose)
    (fun j => (x % 2^(n*w)) <<< ((j*n)*w)) w
    (fun i => (cap i).trans_le (Nat.pow_le_pow_right (by decide) pad))]
  exact ⟨rfl,cap d⟩

#print axioms survivorRead
end Uniform2754.D1.Fresh
