import Uniform2754OrderedGapDot
import Uniform2754OrderedGapForwardReceipt
namespace Alias29.PairLite.Replay
open Finset Uniform2754.Small.Packed Uniform2754.Small.Packed.Columns
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 15000

theorem dot_eq (b d x : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    dot b d x f n = ∑ j ∈ range n, ((x >>> (d*j)) &&& (2^b-1)) * f j := by
  induction n with
  | zero => simp [dot]
  | succ j ih =>
    rw [dot,ih,sum_range_succ,show Nat.shiftLeft 1 b = 2^b by
      change 1 <<< b = _
      rw [Nat.shiftLeft_eq,one_mul]]
    rfl

theorem pack_eq (b : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    pack b f n = ∑ j ∈ range n, f j * (2^b)^j := by
  induction n with
  | zero => simp [pack]
  | succ j ih =>
    rw [pack,ih,sum_range_succ,←pow_mul]
    change _ + (f j <<< (b*j)) = _
    rw [Nat.shiftLeft_eq]

theorem reduce_eq (s x : ℕ) : reduce s x = packedSum s x := by
  change (x * (((1 <<< (256*s))-1)/((1 <<< 256)-1))) >>> (256*(s-1)) = _
  rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,one_mul,pow_mul]
  rfl

theorem send_eq (s m x : ℕ) (K : ℕ → ℕ) :
    send s m x K = scatter s m x K := by
  rw [send,dot_eq,reduce_eq]
  rfl

theorem finish_eq (s m x : ℕ) (H : ℕ → ℕ) :
    finish s m x H = ∑ p ∈ range m, limb (base^s) x p * H p := by
  rw [finish,dot_eq]
  refine sum_congr rfl fun p _ => ?_
  change ((x >>> (256*s*p)) &&& (2^(256*s)-1)) * H p = _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,pow_mul,pow_mul]
  rfl

theorem state_eq (s v : ℕ) (T : ℕ → ℕ) :
    stateWord s v T = ∑ z ∈ range s, limb (2^104) v z * T z := by
  rw [stateWord,dot_eq]
  refine sum_congr rfl fun z _ => ?_
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,pow_mul]
  rfl

#print axioms send_eq
#print axioms finish_eq
#print axioms state_eq
end
end Alias29.PairLite.Replay
