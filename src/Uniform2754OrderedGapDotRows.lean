import Uniform2754OrderedGapDotEq
namespace Alias29.PairLite.Replay
open Finset Uniform2754.Small.Packed Uniform2754.Small.Packed.Columns
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 15000

open Polynomial

theorem digit_limb (v b j : ℕ) : Oriented.digit v b j = limb (2^b) v j := by
  change (v >>> (b*j)) &&& ((1 <<< b)-1) = _
  rw [Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,pow_mul]
  rfl

theorem head_eq (s m z : ℕ) (T : ℕ → ℕ) :
    headRow s m z T = ∑ p ∈ range m, T p * base^(p*s+z) := by
  change (pack (256*s) T m <<< (256*z)) = _
  rw [Nat.shiftLeft_eq,pack_eq,sum_mul]
  refine sum_congr rfl fun p _ => ?_
  rw [pow_add,pow_mul 2 256 s,pow_mul 2 256 z, Nat.mul_comm p s,pow_mul base,mul_assoc]
  rfl

theorem word_eq (s m v : ℕ) (A : ℕ → ℕ → ℕ) :
    stateWord s v (fun z => headRow s m z (A z)) =
    word base s m (fun p z => limb (2^104) v z * A z p) := by
  simp only [state_eq,head_eq,Columns.word,mul_sum,mul_assoc]
  exact sum_comm

theorem pair_eq (s m p : ℕ) (H : ℕ → ℕ → ℕ → ℕ) :
    pairRow s m p H = (terms s m p H).eval base := by
  change ((pack 256 (H 0 p) (m-p) + (pack 256 (H 1 p) (m-p) <<< (256*(s+m-1)))) <<<
    (256*p)) = _
  rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,pow_mul 2 256 p,pow_mul 2 256 (s+m-1)]
  simp only [pack_eq,terms,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  rw [sum_range_succ,sum_range_one,add_mul,sum_mul,sum_mul,sum_mul]
  apply congrArg₂ (· + ·)
  · refine sum_congr rfl fun t _ => ?_
    simp only [Nat.zero_mul,add_zero,pow_add,base]
    ring
  refine sum_congr rfl fun t _ => ?_
  simp only [Nat.one_mul,pow_add,base]
  ring

theorem packed_eq (s m x : ℕ) (H : ℕ → ℕ → ℕ → ℕ) :
    finish s m x (fun p => pairRow s m p H) = packedShort base s m x H := by
  simp only [finish_eq,pair_eq,packedShort]

theorem rate_eq (m : ℕ) (f : ℕ → ℕ) :
    pack 256 f m = Radix.encode base m f := pack_eq _ _ _

#print axioms word_eq
#print axioms packed_eq
end
end Alias29.PairLite.Replay
