import Uniform2754OrderedGapEnvelopePoint
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Capacity
open Contacts Paths Batch Finset Prefix.Mixed Prefix.Mixed.Ending _root_.Alias29.CDF
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000


def allowance (b k x y : ℕ) (m : Mask) :=
  radix b * (8 * (4 * envelope b k x y (masksEquiv m)))

theorem sum_allowance (b k x y : ℕ) (i out : Bool) (hx : x ≤ 24) (hy : y ≤ 24) :
    (∑ d : Mask, if pending d=out then allowance b k x y (needMask i d) else 0) ≤
      16^4 * (8 * 16^(x+y) * denominator b (k+x+y)) := by
  let C := radix b * (8 * (4 * (16 * (16*radix b)^k * (128*radix b)^(x+y))))
  have e (a c r : Bool) : allowance b k x y (fromBits ![i,a,c,r]) =
      C * (band x i a * band y c r) := by
    simp only [allowance,fromBits,Equiv.apply_symm_apply,envelope]
    change radix b * (8 * (4 * (_ * (band x i a * band y c r)))) = _
    unfold C
    ring
  have z : (∑ d : Mask, if pending d=out then allowance b k x y (needMask i d) else 0) =
      C * ((∑ a : Bool, band x i a) * (∑ c : Bool, ∑ r : Bool, band y c r)) := by
    rw [splitPending i out (fun m _ => allowance b k x y m)]
    simp only [trio,e,Fintype.sum_bool]
    ring
  have w : (∑ a : Bool, band x i a) ≤ 256*2^x :=
    (single_le_sum (f:=fun t => ∑ a : Bool, band x t a) (fun _ _ => Nat.zero_le _)
      (mem_univ i)).trans (band_le x hx)
  rw [z]
  refine le_trans (Nat.mul_le_mul_left C (Nat.mul_le_mul w (band_le y hy))) ?_
  unfold C denominator
  have h : (128*radix b)^(x+y) * (2^x*2^y) = 16^(x+y) * (16*radix b)^(x+y) := by
    rw [←pow_add,←mul_pow,←mul_pow]
    congr 1
    ring
  rw [show k+x+y+1 = k+(x+y)+1 by omega,pow_succ (16*radix b),pow_add (16*radix b) k]
  apply le_of_eq
  calc
    _ = 16^4 * 8 * 4 * (16*radix b)^k * (16*radix b) * ((128*radix b)^(x+y) * (2^x*2^y)) := by ring
    _ = _ := by rw [h]; ring

#print axioms sum_allowance
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Capacity
