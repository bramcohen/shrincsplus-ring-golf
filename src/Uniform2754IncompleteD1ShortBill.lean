import Uniform2754IncompleteD1ShortRate
import Uniform2754IncompleteD1MassPass

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def shortTerm (u q k j : ℕ) :=
  firstPaid (shortRow u q) k j * shortRate k j * 2^(28-j)

def shortSum (u q k : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => shortSum u q k n + shortTerm u q k n

theorem shortSumEq (u q k n : ℕ) :
    shortSum u q k n = ∑ j ∈ range n, shortTerm u q k j := by
  induction n with
  | zero => simp [shortSum]
  | succ n ih => rw [shortSum,ih,sum_range_succ]

def shortBill (u q : ℕ) (z : ℕ × ℕ) :=
  if z.1 ≤ q ∧ z.2 = 1 then shortSum u q z.1 (z.1+1) else 0

theorem shortTermEq {u q k j : ℕ} (hq : q ≤ 28) (hk : k ≤ q) (hj : j ≤ k) (z : ℕ × ℕ) :
    (firstPaid (shortRow u q) k j : ℚ) *
      step rankPrice (shortRow u q) 1 (payout z) (firstTarget (shortRow u q) k j) =
    if (k,1) = z then (shortTerm u q k j : ℚ) / 2^76 else 0 := by
  by_cases h : k = 0
  · simp [shortTerm,firstPaid,h]
  rw [shortPayout u q k j hq (by omega)]
  split
  · rw [mul_one,←mul_div_assoc,shortTerm,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      div_eq_div_iff (by positivity) (by positivity),mul_assoc _ ((2:ℚ)^(28-j)),
      ←pow_add,show 28-j+(j+48) = 76 by omega]
  rw [mul_zero,mul_zero]

theorem shortEvalEq {u q : ℕ} (hq : q ≤ 28) (z : ℕ × ℕ) :
    firstEval (shortRow u q) (step rankPrice (shortRow u q) 1 (payout z)) =
      (shortBill u q z : ℚ) / 2^76 / q.factorial := by
  unfold firstEval
  apply congrArg (· / (q.factorial : ℚ))
  change (∑ k ∈ range (q+1), _) = _
  have eq (k) (hk : k ∈ range (q+1)) :
      (∑ j ∈ range (k+1), (firstPaid (shortRow u q) k j : ℚ) *
        step rankPrice (shortRow u q) 1 (payout z) (firstTarget (shortRow u q) k j)) =
      if (k,1) = z then (shortSum u q k (k+1) : ℚ) / 2^76 else 0 := by
    rw [sum_congr rfl (fun j hj => shortTermEq hq (Nat.le_of_lt_succ (mem_range.mp hk))
      (Nat.le_of_lt_succ (mem_range.mp hj)) (u:=u) z)]
    split
    · simp only [shortSumEq,Nat.cast_sum,sum_div]
    · simp
  rw [sum_congr rfl eq]
  rcases z with ⟨a,b⟩
  by_cases hb : b = 1
  · subst b
    simp [shortBill,mem_range,ite_div]
  simp [shortBill,hb,Ne.symm hb]

#print axioms shortEvalEq
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
