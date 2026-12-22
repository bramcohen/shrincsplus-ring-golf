import Uniform2754LightInitCounts
import Uniform2754LightInitZeroWild

/-! UNTESTED. A replacement criterion for `initialDigit`: the root slice and the count tables may both change when the root term agrees where its
guard holds and, only for a nonzero wild count, the counts agree on the finite domain `bareDigit` reads. At zero wild only the root count
is demanded. -/
namespace Uniform2754.LightPriceDigits
open Uniform2754.LightCost Uniform2754.LightCountBill WarmCore.Intake.Light

/-- UNTESTED. The replacement criterion. -/
theorem initialDigit_replace (q k x : Nat) (root root' : Nat → Nat) (r : Nat) (T T' : Counts) (y a c n e : Nat)
    (hroot : y = 0 → c = 0 → k+x ≤ q → root a * T 0 0 0 0 n e = root' a * T' 0 0 0 0 n e)
    (hbare : r ≠ 0 → ∀ z, z < q+1-k-x-y → ∀ d, d < (if z == 0 then 1 else 2) → T y z c d n e = T' y z c d n e) :
    initialDigit q k x root r T y a c n e = initialDigit q k x root' r T' y a c n e := by
  unfold initialDigit
  have h1 : (if y = 0 ∧ c = 0 ∧ k+x ≤ q then root a * T 0 0 0 0 n e else 0) =
      (if y = 0 ∧ c = 0 ∧ k+x ≤ q then root' a * T' 0 0 0 0 n e else 0) := by
    by_cases g : y = 0 ∧ c = 0 ∧ k+x ≤ q
    · rw [if_pos g, if_pos g, hroot g.1 g.2.1 g.2.2]
    · rw [if_neg g, if_neg g]
  have h2 : (if r = 0 then 0 else r * bareDigit q k x T y c n e) =
      (if r = 0 then 0 else r * bareDigit q k x T' y c n e) := by
    by_cases z : r = 0
    · rw [if_pos z, if_pos z]
    · rw [if_neg z, if_neg z, bareDigit_congr q k x T T' y c n e (hbare z)]
  rw [h1, h2]

/-- UNTESTED. At zero wild only the root term is demanded. -/
theorem initialDigit_replace_zero (q k x : Nat) (root root' : Nat → Nat) (T T' : Counts) (y a c n e : Nat)
    (hroot : y = 0 → c = 0 → k+x ≤ q → root a * T 0 0 0 0 n e = root' a * T' 0 0 0 0 n e) :
    initialDigit q k x root 0 T y a c n e = initialDigit q k x root' 0 T' y a c n e :=
  initialDigit_replace q k x root root' 0 T T' y a c n e hroot (fun h => absurd rfl h)

#print axioms initialDigit_replace
#print axioms initialDigit_replace_zero

end Uniform2754.LightPriceDigits
