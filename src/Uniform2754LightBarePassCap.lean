import Uniform2754LightRetainedCeil
import Uniform2754LightWildPrefix

/-! UNTESTED. `barePrefix` bounded by the retained sum of local `splitPass` ceilings on the true active indices, for the bare stages below seven. -/
namespace Uniform2754.LightPriceDigits
open Uniform2754.LightCost Uniform2754.LightCountBill WarmCore.Intake.Light

/-- UNTESTED. `barePrefix <= cap` from per-coordinate `splitPass` ceilings on the active `y, a, c` and a cap on their retained sum. -/
theorem barePrefix_le_cap (D R q k x : Nat) (T : Counts) (p : Nat → Nat → Nat) (K : Lanes)
    (ceil : Nat → Nat → Nat → Nat) (cap : Nat)
    (h : ∀ y, y < q+1-k-x → ∀ a, a < (if x == 0 then 1 else 2) → ∀ c, c < (if y == 0 then 1 else 2) →
      splitPass D R q k x y a c p (bareDigit q k x T y c) K ≤ ceil y a c)
    (hcap : retainedSum q k x ceil ≤ cap) : barePrefix D R q k x T p K ≤ cap := by
  unfold barePrefix
  exact retainedSum_le_cap q k x _ ceil cap h hcap

#print axioms barePrefix_le_cap

end Uniform2754.LightPriceDigits
