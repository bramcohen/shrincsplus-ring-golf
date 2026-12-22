import Uniform2754LightLastSupport

/-! UNTESTED. `bareLast` bounded by fee ceilings given only on the finite label domain, for the stage seven suffix cells. -/
namespace Uniform2754.LightPriceDigits
open Uniform2754.LightCountBill

/-- UNTESTED. `bareLast <= cap` from fee ceilings on the label domain and a cap on the ceiling total. -/
theorem bareLast_le_cap (q k x : Nat) (fee ceil : Labels) (cap : Nat)
    (h : ∀ y z a c d, LastDomain q k x y z a c d → fee y z a c d ≤ ceil y z a c d)
    (hcap : bareLast q k x ceil ≤ cap) : bareLast q k x fee ≤ cap :=
  Nat.le_trans (bareLast_le_of_domain q k x fee ceil h) hcap

#print axioms bareLast_le_cap
end Uniform2754.LightPriceDigits
