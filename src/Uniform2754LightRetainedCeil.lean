import Uniform2754LightPooledCounts
import Uniform2754LightFitStripSum

/-! UNTESTED. The bounded inequality counterpart of the `retainedSum` congruence: per-coordinate ceilings on the actual `y, a, c` ranges bound the
retained sum, from `sumTo_le_sumTo`; for positive stage strip costs. -/
namespace Uniform2754.LightPriceDigits
open Uniform2754.LightCost Uniform2754.LightCountBill WarmCore.Intake.Light

/-- UNTESTED. `retainedSum` is monotone in its summand on the retained ranges. -/
theorem retainedSum_le (q k x : Nat) (v w : Nat → Nat → Nat → Nat)
    (h : ∀ y, y < q+1-k-x → ∀ a, a < (if x == 0 then 1 else 2) → ∀ c, c < (if y == 0 then 1 else 2) →
      v y a c ≤ w y a c) : retainedSum q k x v ≤ retainedSum q k x w := by
  unfold retainedSum
  apply sumTo_le_sumTo
  intro y hy
  apply sumTo_le_sumTo
  intro a ha
  apply sumTo_le_sumTo
  intro c hc
  exact h y hy a ha c hc

/-- UNTESTED. Per-coordinate ceilings and a bound on the ceiling total give a cap on the retained sum. -/
theorem retainedSum_le_cap (q k x : Nat) (v ceil : Nat → Nat → Nat → Nat) (cap : Nat)
    (h : ∀ y, y < q+1-k-x → ∀ a, a < (if x == 0 then 1 else 2) → ∀ c, c < (if y == 0 then 1 else 2) →
      v y a c ≤ ceil y a c) (hcap : retainedSum q k x ceil ≤ cap) : retainedSum q k x v ≤ cap :=
  Nat.le_trans (retainedSum_le q k x v ceil h) hcap

#print axioms retainedSum_le
#print axioms retainedSum_le_cap
end Uniform2754.LightPriceDigits
