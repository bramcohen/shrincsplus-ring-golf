import Uniform2754ChainLateProofDpDirectAssemble
import Uniform2754ChainLateProofDpDirectGridRead

namespace Uniform2754.DirectKernel
open Finset Alias29.Radix
set_option maxHeartbeats 1800000

def ascending (bits : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => ascending bits f n + (f n <<< (bits*n))

theorem ascending_eq (bits : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    ascending bits f n = ∑ j ∈ range n, f j * (2^bits)^j := by
  induction n with
  | zero => simp [ascending]
  | succ n ih => rw [ascending,ih,sum_range_succ,Nat.shiftLeft_eq,pow_mul]

def forwardRows (bits G L : ℕ) (v : ℕ → ℕ → ℕ) :=
  ascending (bits*L) (fun g => ascending bits (v g) L) G

def reverseRows (bits G L M : ℕ) (a : ℕ → ℕ → ℕ) :=
  ascending (bits*(G*L)) (fun e => descending bits (a e) L) M

theorem forwardRows_eq (bits G L : ℕ) (v : ℕ → ℕ → ℕ) :
    forwardRows bits G L v =
      bundle (G := G) (L := L) (2^bits) (fun g q => v g.val q.val) := by
  rw [forwardRows,ascending_eq,←Fin.sum_univ_eq_sum_range,bundle]
  refine sum_congr rfl fun g _ => ?_
  rw [ascending_eq,← Fin.sum_univ_eq_sum_range,sum_mul]
  refine sum_congr rfl fun q _ => ?_
  rw [pow_mul (2:ℕ) bits,←pow_mul (2^bits),mul_assoc,←pow_add, Nat.mul_comm L,
    Nat.add_comm q.val]

theorem reverseRows_eq (bits G L M : ℕ) (a : ℕ → ℕ → ℕ) :
    reverseRows bits G L M a =
      gridRates (M := M) (L := L) (2^bits) G (fun e q => a e.val q.val) := by
  rw [reverseRows,ascending_eq,←Fin.sum_univ_eq_sum_range,gridRates,pack,Fintype.sum_prod_type]
  refine sum_congr rfl fun e _ => ?_
  rw [descending_eq,←Fin.sum_univ_eq_sum_range,sum_mul]
  refine sum_congr rfl fun q _ => ?_
  simp only [rateIndex]
  rw [pow_mul (2:ℕ) bits,←pow_mul (2^bits),mul_assoc,←pow_add,
    Nat.mul_comm (G*L),←Nat.mul_assoc, Nat.add_comm (L-1-q.val)]

def grid (bits G L M : ℕ) (v a : ℕ → ℕ → ℕ) :=
  grab bits L (M*G) (forwardRows bits G L v * reverseRows bits G L M a)

theorem grid_eq (bits G L M : ℕ) (v a : ℕ → ℕ → ℕ) :
    grab bits L (M*G)
      (bundle (G := G) (L := L) (2^bits) (fun g q => v g.val q.val) *
       gridRates (M := M) (L := L) (2^bits) G (fun e q => a e.val q.val)) =
      grid bits G L M v a := by
  rw [grid,forwardRows_eq,reverseRows_eq]

#print axioms grid_eq
end Uniform2754.DirectKernel
