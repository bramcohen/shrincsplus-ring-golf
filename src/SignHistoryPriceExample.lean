import SignHistoryPrice

/-! A test of the slot boundary in the signing moment. Charge one
block for each visit and one more for a retry. A call with all 25
slots spent would cost three, but there is no such call. -/

namespace Alias29.SignRetry.PaidLoop.HistoryExample
open ShrincsGolf Alias29.Contest
open scoped BigOperators
noncomputable section
set_option autoImplicit false

def model : PaidLoop Nat Bool where
  start := 0
  setup := 0
  visit _ _ used a := if a then .retry (used+1) else .skip used
  charge _ _ used a := if used < 25 then if a then 2 else 1 else 3

local notation "z" => blockRate BUDGET_SIGN
def value (n k _ : Nat) := z ^ (n+k)

theorem indexed : model.Indexed (AtCount id (2^25) 25) value := by
  apply indexed_of_count
  · intro n k s _ _
    exact one_le_pow₀ (blockRate_one _)
  · intro n k s _ a
    cases a <;> rfl
  intro n k used h _
  have lt : used < 25 := by simp only [id] at h; omega
  have eq (a : Bool) :
      z ^ model.charge n k used a * continuation value n k (model.visit n k used a) =
      value (n+1) (k+1) used := by
    cases a <;> simp only [model, lt, Bool.false_eq_true, if_false, if_true, continuation, value,
      ← pow_add] <;> congr 1 <;> omega
  simp only [stepPrice, eq, Fintype.expect_const, le_refl]

theorem live :
    let W := model.entryPrice (2^25) (value (2^25) 25 0)
    model.Bound (2^25) 25 (fun _ => True) W ∧ W (2^25) 25 0 = z ^ (2^25+25) :=
  indexed.of_count rfl

/-- A predicate on the state alone cannot validate this particular
price table. It must contain state 25 and price it at positive slots. -/
theorem no_state_price (safe : Nat → Prop) : ¬ model.Bound (2^25) 25 safe value := by
  intro b
  have full (i : Nat) : safe i := by
    induction i with
    | zero => exact b.init
    | succ i ih => exact b.next 0 (by decide) 0 (by decide) i ih true
  have bad := b.step 0 (by decide) 0 (by decide) 25 (full 25)
  have hz : 1 < z := Real.one_lt_rpow (by norm_num) (by unfold BUDGET_SIGN; positivity)
  have lower : z ^ 3 ≤ model.stepPrice value 0 0 25 := by
    rw [← Fintype.expect_const (ι := Bool) (z ^ 3)]
    apply Finset.expect_le_expect
    intro a _
    have ge : 1 ≤ continuation value 0 0 (model.visit 0 0 25 a) := by
      cases a <;> exact one_le_pow₀ hz.le
    exact le_mul_of_one_le_right (by positivity) ge
  exact (pow_lt_pow_right₀ hz (by decide : 2 < 3)).not_ge (lower.trans bad)

#print axioms indexed
#print axioms live
#print axioms no_state_price
end
end Alias29.SignRetry.PaidLoop.HistoryExample
