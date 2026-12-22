import Uniform2754LightRetainedCeil
import Uniform2754LightSplitPrefix

/-! UNTESTED. `splitPrefix` for the nonfinal stages bounded through the active `splitPass` terms by the retained sum of ceilings. -/
namespace Uniform2754.LightPriceDigits
open Uniform2754.LightCost Uniform2754.LightCountBill WarmCore.Intake.Light

/-- UNTESTED. `splitPrefix <= cap` from per-coordinate `splitPass` ceilings on the active `y, a, c` and a cap on their retained sum. -/
theorem splitPrefix_le_cap (D R q k x : Nat) (ordinary : Labels) (wild : Nat) (T : Counts)
    (p : Nat → Nat → Nat) (K : Lanes) (ceil : Nat → Nat → Nat → Nat) (cap : Nat)
    (h : ∀ y, y < q+1-k-x → ∀ a, a < (if x == 0 then 1 else 2) → ∀ c, c < (if y == 0 then 1 else 2) →
      splitPass D R q k x y a c p (pooledDigit q k x ordinary wild T y a c) K ≤ ceil y a c)
    (hcap : retainedSum q k x ceil ≤ cap) : splitPrefix D R q k x ordinary wild T p K ≤ cap := by
  unfold splitPrefix
  exact retainedSum_le_cap q k x _ ceil cap h hcap

#print axioms splitPrefix_le_cap

end Uniform2754.LightPriceDigits
