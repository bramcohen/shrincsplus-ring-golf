import Uniform2754IncompleteD1LaneSum
import Uniform2754IncompleteSideDigitVec
import Mathlib.Data.Nat.Choose.Basic
namespace Uniform2754.SideEval.Wide.Thinning
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option Elab.async false

def kernel (w q : ℕ) := vec w (q+1) (fun i => q.factorial / (q-i).factorial)

def source (w q : ℕ) (m : ℕ → ℕ) :=
  vec w (q+1) (fun k => k.factorial * m k)

def thin (q : ℕ) (m : ℕ → ℕ) (j : ℕ) :=
  ∑ k ∈ range (q+1), k.choose j * m k

variable {q w k j : ℕ}

theorem single (jk : j ≤ k) (kq : k ≤ q) (m : ℕ) :
    k.factorial * m * (q.factorial / (k-j).factorial) =
      q.factorial * j.factorial * (k.choose j * m) := by
  have h : (k-j).factorial ∣ q.factorial := Nat.factorial_dvd_factorial (by omega)
  rw [←Nat.choose_mul_factorial_mul_factorial jk]
  conv_rhs => lhs; lhs; rw [←Nat.div_mul_cancel h]
  ac_rfl

theorem kernelAt (cap : q.factorial < 2^w) (i : ℕ) :
    digit w i (kernel w q) =
      if i ≤ q then q.factorial / (q-i).factorial else 0 := by
  have h (a : ℕ) (_ : a < q+1) : q.factorial / (q-a).factorial < 2^w :=
    (Nat.div_le_self _ _).trans_lt cap
  unfold kernel
  split
  · exact digitVec h (by omega)
  · exact digitHigh (vecBound h) (by omega)

theorem shifted (cap : q.factorial < 2^w) (le : k ≤ q) (j m : ℕ) :
    k.factorial * m * digit w (q+j) (kernel w q <<< (k*w)) =
      q.factorial * j.factorial * (k.choose j * m) := by
  rw [shiftDigit,if_pos (by omega : k ≤ q+j),kernelAt cap]
  by_cases h : j ≤ k
  · rw [if_pos (by omega : q+j-k ≤ q),show q-(q+j-k) = k-j by omega]
    exact single h le m
  · rw [if_neg (by omega : ¬ q+j-k ≤ q),Nat.choose_eq_zero_of_lt (by omega : k < j)]
    simp

#print axioms shifted
end Uniform2754.SideEval.Wide.Thinning
