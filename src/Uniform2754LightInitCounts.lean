import Uniform2754LightInitialDigit

/-! UNTESTED. The count indices that `bareDigit` reads are `T y z c d n e` with `z < q+1-k-x-y` and `d < 1` for `z = 0`, else `d < 2`. A
congruence on that finite domain is given for `bareDigit` and for `initialDigit`. -/
namespace Uniform2754.LightPriceDigits
open Uniform2754.LightCost Uniform2754.LightCountBill WarmCore.Intake.Light

/-- UNTESTED. Termwise equality below `n` gives equal sums. -/
theorem sumTo_congr_lt (f g : Nat → Nat) (n : Nat) (h : ∀ j, j < n → f j = g j) : sumTo f n = sumTo g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumTo_succ, sumTo_succ, ih (fun j hj => h j (by omega)), h n (by omega)]

/-- UNTESTED. `bareDigit` reads the counts only on the finite domain. -/
theorem bareDigit_congr (q k x : Nat) (T T' : Counts) (y c n e : Nat)
    (h : ∀ z, z < q+1-k-x-y → ∀ d, d < (if z == 0 then 1 else 2) → T y z c d n e = T' y z c d n e) :
    bareDigit q k x T y c n e = bareDigit q k x T' y c n e := by
  unfold bareDigit
  apply sumTo_congr_lt
  intro z hz
  apply sumTo_congr_lt
  intro d hd
  exact h z hz d hd

/-- UNTESTED. `initialDigit` reads the root count `T 0 0 0 0 n e` where the root guard holds, and the bare counts only for a nonzero wild count. -/
theorem initialDigit_congr (q k x : Nat) (root : Nat → Nat) (r : Nat) (T T' : Counts) (y a c n e : Nat)
    (hroot : y = 0 → c = 0 → k+x ≤ q → T 0 0 0 0 n e = T' 0 0 0 0 n e)
    (hbare : r ≠ 0 → ∀ z, z < q+1-k-x-y → ∀ d, d < (if z == 0 then 1 else 2) → T y z c d n e = T' y z c d n e) :
    initialDigit q k x root r T y a c n e = initialDigit q k x root r T' y a c n e := by
  unfold initialDigit
  have h1 : (if y = 0 ∧ c = 0 ∧ k+x ≤ q then root a * T 0 0 0 0 n e else 0) =
      (if y = 0 ∧ c = 0 ∧ k+x ≤ q then root a * T' 0 0 0 0 n e else 0) := by
    by_cases g : y = 0 ∧ c = 0 ∧ k+x ≤ q
    · rw [if_pos g, if_pos g, hroot g.1 g.2.1 g.2.2]
    · rw [if_neg g, if_neg g]
  have h2 : (if r = 0 then 0 else r * bareDigit q k x T y c n e) =
      (if r = 0 then 0 else r * bareDigit q k x T' y c n e) := by
    by_cases z : r = 0
    · rw [if_pos z, if_pos z]
    · rw [if_neg z, if_neg z, bareDigit_congr q k x T T' y c n e (hbare z)]
  rw [h1, h2]

#print axioms bareDigit_congr
#print axioms initialDigit_congr

end Uniform2754.LightPriceDigits
