import Uniform2754LightInitialDigit

/-! UNTESTED. In `initialDigit` with a zero wild count the tail counts do not enter: the only surviving count is the root count
`T 0 0 0 0 n e`, and off the root guard the digit vanishes. -/
namespace Uniform2754.LightPriceDigits
open Uniform2754.LightCost Uniform2754.LightCountBill WarmCore.Intake.Light

/-- UNTESTED. `initialDigit` at wild count zero. -/
theorem initialDigit_zero_wild (q k x : Nat) (root : Nat → Nat) (T : Counts) (y a c n e : Nat) :
    initialDigit q k x root 0 T y a c n e =
      (if y = 0 ∧ c = 0 ∧ k+x ≤ q then root a * T 0 0 0 0 n e else 0) := by
  simp [initialDigit]

/-- UNTESTED. Off the root guard the digit is zero. -/
theorem initialDigit_zero_wild_off (q k x : Nat) (root : Nat → Nat) (T : Counts) (y a c n e : Nat)
    (h : ¬ (y = 0 ∧ c = 0 ∧ k+x ≤ q)) : initialDigit q k x root 0 T y a c n e = 0 := by
  rw [initialDigit_zero_wild, if_neg h]

/-- UNTESTED. Two count tables agreeing at the root count give the same digit, whatever the tail counts. -/
theorem initialDigit_zero_wild_congr (q k x : Nat) (root : Nat → Nat) (T T' : Counts) (y a c n e : Nat)
    (h : T 0 0 0 0 n e = T' 0 0 0 0 n e) :
    initialDigit q k x root 0 T y a c n e = initialDigit q k x root 0 T' y a c n e := by
  rw [initialDigit_zero_wild, initialDigit_zero_wild]
  by_cases g : y = 0 ∧ c = 0 ∧ k+x ≤ q
  · rw [if_pos g, if_pos g, h]
  · rw [if_neg g, if_neg g]

#print axioms initialDigit_zero_wild
#print axioms initialDigit_zero_wild_off
#print axioms initialDigit_zero_wild_congr

end Uniform2754.LightPriceDigits
