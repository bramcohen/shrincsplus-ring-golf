import PaidPrefixRefresh

/-! A two-visit example separating prefix-weighted and fixed-table prices.
One outside bit decides every visit. False issues at once and true always
retries. The first visit exposes the bit, so the second must keep it.
Every visit costs one block. This tests the pricing interface only. -/

namespace Alias29.SignRetry.PaidLoop.Example
open ShrincsGolf Alias29.Contest
open scoped BigOperators
noncomputable section
set_option autoImplicit false

def loop (x : Bool) : PaidLoop Unit Unit where
  visit _ _ _ _ := if x then .retry () else .issue
  charge _ _ _ _ := 1
  setup := 0
  start := ()

def access : Access Unit Bool where
  ready n k _ _ := n = k ∧ n ≤ 2
  free n _ _ x y := n ≤ 1 → y = x

local notation "R" => blockRate BUDGET_SIGN

def value (n _ : Nat) (_ : Unit) : ℝ :=
  match n with
  | 0 => 1
  | 1 => R
  | _+2 => (R + R*R) / 2

private def refresh (n _ : Nat) (_ _ : Unit) (x o : Bool) := if n = 0 then x else o

private theorem valid : access.Bound loop value := by
  refine ⟨fun _ _ _ _ => le_rfl, ?_, ?_, ?_⟩
  · intro n s x ready
    rw [show n = 0 from ready.1]
    exact le_rfl
  · rintro n k s x ⟨eq, bound⟩ b l t go
    cases x
    · cases go
    · change Access.Next k (.retry ()) l t at go
      cases go
      refine ⟨⟨Nat.succ.inj eq, by omega⟩, fun y hy => ?_⟩
      have same : y = true := hy (by omega)
      subst y
      exact ⟨fun _ => rfl, rfl, rfl⟩
  apply access.resample loop value refresh
  · intro n k s b G
    by_cases hn : n = 0 <;> simp [refresh, hn]
  · intro n k s x _ b o h
    simp [refresh, show n = 0 by omega]
  · rintro n k s x ⟨_, bound⟩
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · cases x <;> simp [Access.price, refresh, loop, continuation, value]
    · simp [Access.price, refresh, loop, continuation, value,
          Finset.expect_eq_sum_div_card, add_comm]

theorem averaged : (𝔼 x, (loop x).moment 2 2 ()) ≤ value 2 2 () := by
  have init : access.Start loop 2 2 := fun _ =>
    ⟨⟨rfl, le_rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩
  simpa [loop] using access.initial loop value valid init

/-- The same entry price is too small at the retry-only table. -/
theorem strict : value 2 2 () < (loop true).stepPrice value 1 1 () := by
  have gt : 1 < R := Real.one_lt_rpow (by norm_num)
    (by norm_num [BUDGET_SIGN])
  have less : R < R*R := (one_mul _).symm.trans_lt
    (mul_lt_mul_of_pos_right gt (zero_lt_one.trans gt))
  simp [stepPrice, loop, value, continuation]
  linarith only [less]

#print axioms averaged
#print axioms strict
end
end Alias29.SignRetry.PaidLoop.Example
