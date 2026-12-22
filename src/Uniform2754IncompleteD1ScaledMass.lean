import Uniform2754IncompleteD1TaylorStrict
namespace Uniform2754.SideEval.Wide.Thinning
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option Elab.async false

/-- Store a source field in units of k! and interpret it with one common
factor q! across the whole layer. No divisibility test on the field is needed. -/
def mass (q : ℕ) (x : ℕ → ℕ) (k : ℕ) := (q.factorial / k.factorial) * x k

theorem massFactor {k q : ℕ} (h : k ≤ q) (x : ℕ → ℕ) :
    k.factorial * mass q x k = q.factorial * x k := by
  rw [mass,←Nat.mul_assoc,Nat.mul_div_cancel' (Nat.factorial_dvd_factorial h)]

theorem massTerm {j k q : ℕ} (hj : j ≤ k) (hk : k ≤ q) (x : ℕ → ℕ) :
    x k * (q.factorial / (k-j).factorial) = j.factorial * (k.choose j * mass q x k) := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos q)
  rw [←Nat.mul_assoc,←massFactor hk,←Nat.mul_assoc,single hj hk]

theorem strictMassDigit {q w : ℕ} (x : ℕ → ℕ) (cap : q.factorial < 2^w)
    (room : ∑ k ∈ range (q+1), x k * q.factorial < 2^w) (j : ℕ) :
    digit w (q+j) (vec w (q+1) x * strictKernel w q) =
      j.factorial * strictThin q (mass q x) j := by
  have small (i : ℕ) :
      ∑ k ∈ range (q+1), x k * digit w i (strictKernel w q <<< (k*w)) < 2^w := by
    refine lt_of_le_of_lt (sum_le_sum ?_) room
    intro k _
    apply Nat.mul_le_mul_left
    rw [shiftDigit]
    split
    · rw [strictAt cap]
      split
      · exact Nat.div_le_self _ _
      · exact Nat.zero_le _
    · exact Nat.zero_le _
  have eq : vec w (q+1) x * strictKernel w q =
      ∑ k ∈ range (q+1), x k * (strictKernel w q <<< (k*w)) := by
    rw [vec,_root_.Alias29.Radix.encode,sum_mul]
    apply sum_congr rfl
    intro k _
    rw [Nat.shiftLeft_eq,Nat.mul_comm k w,pow_mul]
    ac_rfl
  rw [eq,weightedLaneSum _ x (fun k => strictKernel w q <<< (k*w)) w small,strictThin,mul_sum]
  apply sum_congr rfl
  intro k hk
  have le := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [shiftDigit,if_pos (by omega : k ≤ q+j),strictAt cap]
  by_cases h : j < k
  · rw [if_pos (by omega : q+j-k < q),if_pos h,show q-(q+j-k) = k-j by omega]
    exact massTerm h.le le _
  · rw [if_neg (by omega : ¬ q+j-k < q),if_neg h,mul_zero,mul_zero]

#print axioms strictMassDigit
end Uniform2754.SideEval.Wide.Thinning
