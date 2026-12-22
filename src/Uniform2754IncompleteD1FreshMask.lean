import Uniform2754IncompleteD1StripeShift

namespace Uniform2754.D1.Fresh
open Finset
open Uniform2754.SideEval.Wide (digit)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

open Uniform2754.SideEval.Wide (ones)

theorem lowFields (w k t : ℕ) (le : k ≤ t) :
    foldNat (fun i => if i < k then (2^w-1) <<< (i*w) else 0) t =
      2^(k*w)-1 := by
  induction t generalizing k with
  | zero =>
    have : k = 0 := by omega
    simp [this,foldNat]
  | succ t ih =>
    rw [foldNat]
    by_cases eq : k = t+1
    · subst k
      rw [if_pos (by omega)]
      have trim : foldNat (fun i => if i < t+1 then (2^w-1) <<< (i*w) else 0) t =
          2^(t*w)-1 := by
        rw [←ih t le_rfl,foldNatSum,foldNatSum]
        apply sum_congr rfl
        intro i hi
        have h := mem_range.mp hi
        rw [if_pos h,if_pos (by omega)]
      rw [trim,Nat.shiftLeft_eq,Nat.sub_mul,one_mul,Nat.succ_mul,pow_add,mul_comm (2^w)]
      have pos : 0 < (2:ℕ)^(t*w) := by positivity
      have big := Nat.le_mul_of_pos_right (2^(t*w)) (by positivity : 0 < (2:ℕ)^w)
      omega
    rw [if_neg (by omega),add_zero,ih _ (by omega)]

def fastFresh (w t n a x : ℕ) :=
  (x &&& (ones (t*w) n * (2^((t-a)*w)-1))) <<< (a*w)

theorem fastFreshEq (w t n a x : ℕ) :
    fastFresh w t n a x = freshShift w t n a x := by
  have ok (i : ℕ) : i+a < t ↔ i < t-a := by omega
  simp only [fastFresh,freshShift,stripeMask,decide_eq_true_eq,ok,lowFields w _ t (Nat.sub_le t a)]

#print axioms fastFreshEq
end Uniform2754.D1.Fresh
