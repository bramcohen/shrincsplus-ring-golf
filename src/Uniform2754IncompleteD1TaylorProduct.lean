import Uniform2754IncompleteD1Taylor
namespace Uniform2754.SideEval.Wide.Thinning
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option Elab.async false

variable {q w : ℕ}

theorem expansion (w q : ℕ) (m : ℕ → ℕ) :
    source w q m * kernel w q =
      ∑ k ∈ range (q+1), k.factorial * m k * (kernel w q <<< (k*w)) := by
  rw [source,vec,_root_.Alias29.Radix.encode,sum_mul]
  apply sum_congr rfl
  intro k _
  rw [Nat.shiftLeft_eq,Nat.mul_comm k w,pow_mul]
  ac_rfl

theorem product (m : ℕ → ℕ) (cap : q.factorial < 2^w)
    (room : ∑ k ∈ range (q+1), k.factorial * m k * q.factorial < 2^w) (j : ℕ) :
    digit w (q+j) (source w q m * kernel w q) = q.factorial * j.factorial * thin q m j := by
  have small (i : ℕ) :
      ∑ k ∈ range (q+1), k.factorial * m k * digit w i (kernel w q <<< (k*w)) < 2^w := by
    refine lt_of_le_of_lt (sum_le_sum ?_) room
    intro k _
    apply Nat.mul_le_mul_left
    rw [shiftDigit]
    split
    · rw [kernelAt cap]
      split
      · exact Nat.div_le_self _ _
      · exact Nat.zero_le _
    · exact Nat.zero_le _
  rw [expansion,weightedLaneSum _ (fun k => k.factorial * m k)
    (fun k => kernel w q <<< (k*w)) w small,thin,mul_sum]
  exact sum_congr rfl fun k hk => shifted cap (Nat.le_of_lt_succ (mem_range.mp hk)) j (m k)

#print axioms product
end Uniform2754.SideEval.Wide.Thinning
