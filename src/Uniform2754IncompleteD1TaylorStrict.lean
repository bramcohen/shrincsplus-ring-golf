import Uniform2754IncompleteD1TaylorProduct
namespace Uniform2754.SideEval.Wide.Thinning
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option Elab.async false

def strictKernel (w q : ℕ) := vec w q (fun i => q.factorial / (q-i).factorial)

def strictThin (q : ℕ) (m : ℕ → ℕ) (j : ℕ) :=
  ∑ k ∈ range (q+1), if j < k then k.choose j * m k else 0

theorem kernelSplit (w q : ℕ) :
    kernel w q = strictKernel w q + q.factorial * (2^w)^q := by
  simp only [kernel,strictKernel,vec,_root_.Alias29.Radix.encode,sum_range_succ,
    Nat.sub_self,Nat.factorial_zero,Nat.div_one]

theorem thinSplit (q : ℕ) (m : ℕ → ℕ) {j : ℕ} (hj : j ≤ q) :
    thin q m j = strictThin q m j + m j := by
  have h (k : ℕ) : k.choose j * m k =
      (if j < k then k.choose j * m k else 0) + if k = j then m j else 0 := by
    rcases lt_trichotomy k j with l|e|g
    · rw [Nat.choose_eq_zero_of_lt l,if_neg l.ne,if_neg (by omega : ¬ j < k)]
      simp
    · simp [e]
    · simp [g,g.ne']
  unfold thin strictThin
  rw [sum_congr rfl (fun k _ => h k),sum_add_distrib]
  simp [mem_range.mpr (Nat.lt_succ_of_le hj)]

theorem strictAt {q w : ℕ} (cap : q.factorial < 2^w) (i : ℕ) :
    digit w i (strictKernel w q) =
      if i < q then q.factorial / (q-i).factorial else 0 := by
  have h (a : ℕ) (_ : a < q) : q.factorial / (q-a).factorial < 2^w :=
    (Nat.div_le_self _ _).trans_lt cap
  unfold strictKernel
  split
  · exact digitVec h (by omega)
  · exact digitHigh (vecBound h) (by omega)

theorem strictProduct {q w : ℕ} (m : ℕ → ℕ) (cap : q.factorial < 2^w)
    (room : ∑ k ∈ range (q+1), k.factorial * m k * q.factorial < 2^w) (j : ℕ) :
    digit w (q+j) (source w q m * strictKernel w q) =
      q.factorial * j.factorial * strictThin q m j := by
  have small (i : ℕ) :
      ∑ k ∈ range (q+1), k.factorial * m k * digit w i (strictKernel w q <<< (k*w)) < 2^w := by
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
  have e : source w q m * strictKernel w q =
      ∑ k ∈ range (q+1), k.factorial * m k * (strictKernel w q <<< (k*w)) := by
    rw [source,vec,_root_.Alias29.Radix.encode,sum_mul]
    apply sum_congr rfl
    intro k _
    rw [Nat.shiftLeft_eq,Nat.mul_comm k w,pow_mul]
    ac_rfl
  rw [e,weightedLaneSum _ (fun k => k.factorial * m k)
    (fun k => strictKernel w q <<< (k*w)) w small,strictThin,mul_sum]
  apply sum_congr rfl
  intro k hk
  have le := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [shiftDigit,if_pos (by omega : k ≤ q+j),strictAt cap]
  by_cases h : j < k
  · rw [if_pos (by omega : q+j-k < q),if_pos h,show q-(q+j-k) = k-j by omega]
    exact single h.le le _
  · rw [if_neg (by omega : ¬ q+j-k < q),if_neg h,mul_zero,mul_zero]

#print axioms strictProduct
#print axioms kernelSplit
#print axioms thinSplit
end Uniform2754.SideEval.Wide.Thinning
