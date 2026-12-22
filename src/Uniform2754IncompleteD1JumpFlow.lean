import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Uniform2754IncompleteD1JumpState

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

theorem jumpFlow {r : Row} (lo : 1 < r.width) (hi : r.width ≤ 64)
    (last : 4 ≤ r.last) {t : ℕ} (pos : 0 < t) (ht : t < 3)
    (p : Price) (f : State → ℚ) (c k b : ℕ) (xs : List ℕ) :
    step p r t f (jumpState r c k b xs) =
      if k = 0 then 0 else
        binomial k (fun i => f (jumpState r c i (quietBit t k b i)
          (quietRest k b i xs).mergeSort)) / 2^k := by
  rw [quietStep lo hi ht.le (by omega : t < r.last) p f (jumpState r c k b xs)
    (jumpState r c k b xs) (jumpReset pos ht.le _) rfl
    (bit:=b) (quietShape c k b xs)]
  by_cases hk : k = 0
  · simp [binomial,quietValue,jumpState,quietState,hk]
  rw [if_neg hk]
  change binomial k _ = _
  unfold binomial
  rw [div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [←div_eq_mul_inv,quietValue,show (jumpState r c k b xs).center = k from rfl,
    if_neg hk,reward,jumpTarget last ht.le c k b i xs (Nat.pos_of_ne_zero hk),if_neg ht.ne,
    amount,multiplier]
  have op : closing r t = false := by
    simp [closing,show t%4 ≠ 3 by omega,show t ≠ r.last by omega]
  simp only [op,Bool.false_eq_true,if_false,mul_one]
  change (k.choose i : ℚ) * ((↑(4:ℕ) : ℚ) / 2^(k+2) * _) = _
  rw [pow_add,div_mul_eq_mul_div,←mul_div_assoc,div_eq_div_iff (by positivity) (by positivity)]
  norm_num
  ring

#print axioms jumpFlow
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
