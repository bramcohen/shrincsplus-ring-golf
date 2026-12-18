import Alias29CandidatePlan
import Alias29ContactsFirst
namespace Alias29.Integer
open Finset Radix
set_option exponentiation.threshold 70000
theorem chooseEq (q k : ℕ) : choose q k = q.choose k := by
  induction k with
  | zero => simp [choose]
  | succ k ih =>
    rw [choose,ih,←Nat.choose_succ_right_eq,Nat.mul_div_cancel _ (by omega)]
theorem merged (x i : ℕ) (h : x < B) (hi : i < 66) : unpack B (merge x) i = x := by
  have he : merge x = encode B 66 (fun _ => x) := by
    rw [merge,encode,←mul_sum]
    congr 1
  rw [he,extract _ (by decide) _ _ (fun _ _ => h) i hi]
theorem memoEq (f : ℕ → ℕ) (x : ℕ) : memo f x = f x := by cases x <;> rfl
theorem atShift (x i : ℕ) : (x >>> (W*i))%B = unpack B x i := by
  rw [Radix.field,Nat.shiftRight_eq_div_pow,B,pow_mul]
end Alias29.Integer
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset _root_.Alias29
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 70000
def baseFits (u q : ℕ) := ∀ k ≤ q, 11 ≤ k → Integer.uniform u q 11 k < Integer.B
theorem basePrice (u q k i : ℕ) (h : baseFits u q) (hk : k ≤ q) (hi : i < 66) :
    price u q 0 (zeroState k) i ≤ dyad (Radix.unpack Integer.B (Integer.launch u q k) i) := by
  rw [Integer.launch]
  unfold price
  rw [if_neg (by decide : (0:ℕ)≠11)]
  by_cases t : 11 ≤ k
  · rw [if_pos t,if_neg (show ¬ eligible 0 (zeroState k) by simp [eligible,zeroState,not_lt.mpr t]),Integer.merged _ _ (h k hk t) hi]
    simp [envelope,reservePower,zeroState]
  rw [if_neg t,if_pos (show eligible 0 (zeroState k) by simp [eligible,zeroState,lt_of_not_ge t]),Integer.memoEq]
  apply le_trans (min_le_left _ _)
  simp [precise,Count.loc,Integer.tagKey,zeroState]
theorem initialBill (u q i : ℕ) (h : baseFits u q) (hi : i < 66) :
    (∑ k ∈ range (q+1), (q.choose k:ℚ) * (((u-1:ℕ):ℚ)^(q-k) * price u q 0 (zeroState k) i))
    ≤ dyad (Integer.finishAt u q i) := by
  rw [Integer.finishAt,Integer.summed,dyad,Nat.cast_sum,Finset.sum_div]
  apply sum_le_sum
  intro k hk
  have he := basePrice u q k i h (Nat.le_of_lt_succ (mem_range.mp hk)) hi
  rw [Integer.atShift,Integer.chooseEq,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,mul_assoc,mul_div_assoc,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity)
#print axioms initialBill
end
end Short2755.Primary.RootGame.Alias29.Reentry
