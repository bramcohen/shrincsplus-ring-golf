import Uniform2754IncompleteSideSweep
import Uniform2754IncompleteSidePlaneLanes
namespace Uniform2754.SideEval.Wide
open Finset Alias29.Radix
set_option maxHeartbeats 2400000

theorem digitAt (w z i : ℕ) :
    (z >>> (i*w)) &&& ((1 <<< w)-1) = unpack (2^w) z i := by
  rw [Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]
  induction i generalizing z with
  | zero => simp [unpack]
  | succ i ih =>
    rw [unpack,←ih,Nat.div_div_eq_div_mul,Nat.succ_mul,add_comm (i*w),pow_add]

theorem coeff (w n : ℕ) (a b : ℕ → ℕ) (hn : 0 < n)
    (lim : ∀ i < n, ∀ j < n, n*n*(a i*b j) < 2^w) :
    ((vec w n a * vec w n b) >>> ((n-1)*w)) &&& ((1 <<< w)-1) =
      ∑ i ∈ range n, a i*b (n-1-i) := by
  let wt := fun p : Fin n × Fin n => a p.1.val * b p.2.val
  let deg := fun p : Fin n × Fin n => p.1.val + p.2.val
  have mul : vec w n a * vec w n b = pack (2^w) wt deg := by
    unfold vec encode pack
    rw [Fintype.sum_prod_type,←Fin.sum_univ_eq_sum_range,←Fin.sum_univ_eq_sum_range,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold wt deg
    rw [pow_add]
    ring
  have small : (∑ p, wt p) < 2^w := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (n*n))
    rw [mul_sum]
    calc
      _ < ∑ _ : Fin n × Fin n, 2^w := by
        have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
        exact sum_lt_sum_of_nonempty univ_nonempty fun p _ => lim _ p.1.isLt _ p.2.isLt
      _ = n*n*2^w := by simp
  rw [digitAt,mul,recover _ _ _ (2*n) (by unfold deg; intro p; omega) small _ (by omega)]
  rw [atDegree,sum_filter]
  rw [Fintype.sum_prod_type,←Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  let j : Fin n := ⟨n-1-i.val,by omega⟩
  rw [sum_eq_single j]
  · simp [deg,wt,j,show i.val+(n-1-i.val)=n-1 by omega]
  · intro k _ ne
    have h : i.val+k.val ≠ n-1 := by
      intro e
      apply ne
      exact Fin.ext (by dsimp [j]; omega)
    simp [deg,h]
  · simp

#print axioms coeff
end Uniform2754.SideEval.Wide
