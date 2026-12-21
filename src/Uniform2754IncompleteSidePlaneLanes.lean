import Uniform2754IncompleteSidePlaneBits
import Uniform2754IncompleteSidePlaneRange
namespace Uniform2754.SideEval.Wide
open Finset Alias29.Radix
set_option maxHeartbeats 1800000
variable {w t n : ℕ}

theorem grouping (z : ℕ → ℕ) (n t : ℕ) :
    ∑ i ∈ range (n*t), z i =
      ∑ d ∈ range n, ∑ k ∈ range t, z (d*t+k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

theorem laneSum (ht : 0 < t) (f : ℕ → ℕ → ℕ) :
    (∑ k ∈ range t, (vec (t*w) n (f k) <<< (k*w))) =
      vec w (n*t) (fun i => f (i%t) (i/t)) := by
  unfold vec encode
  simp only [Nat.shiftLeft_eq,sum_mul]
  rw [grouping _ n t,sum_comm]
  refine sum_congr rfl fun d _ => sum_congr rfl fun k hk => ?_
  have lt := mem_range.mp hk
  rw [mul_comm d t,Nat.mul_add_mod,Nat.mod_eq_of_lt lt,Nat.mul_add_div ht,Nat.div_eq_of_lt lt,add_zero]
  rw [←pow_mul,←pow_mul,mul_assoc,←pow_add]
  rw [show t*w*d+k*w = w*(t*d+k) by ring]


def units (L j x h t : ℕ) (c : ℕ → ℕ) (i : ℕ) :=
  paid L ((2*x+1)*2^(10-j)+i/t) j x h 0 (c (i%t))

theorem lanePrices (ht : 0 < t) (hw : 17 ≤ t*w) (hn : n ≤ 2048)
    {j L h : ℕ} (hj : j ≤ 10) (hl : L*2^h ≤ 2048)
    (x : ℕ) (c : ℕ → ℕ) (hc : ∀ k < t, c k ≤ 28) :
    (∑ k ∈ range t, (rates (t*w) n L h (c k) j <<< (k*w))) =
      vec w (n*t) (units L j x h t c) := by
  unfold units
  rw [←laneSum ht (fun k d => paid L ((2*x+1)*2^(10-j)+d) j x h 0 (c k))]
  refine sum_congr rfl fun k hk => ?_
  rw [ratesEq hw hn hj x h _ hl (hc k (mem_range.mp hk))]

#print axioms lanePrices
end Uniform2754.SideEval.Wide
