import Uniform2754LightFitRootPrefix
import Uniform2754LightRootFields

/-! UNTESTED. The root row of `fromStrips q (rootFields raw hits) s` reads only the twelve raw values (after `max 1`) and the twenty-four hits at
the width `i`; the strip family does not enter. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightRootRead Uniform2754.LightRowPlan Uniform2754.LightCost
open Uniform2754.LightWidthFactors

/-- UNTESTED. Two strip payloads over root fields with the same flexible raw values and the same hits at width `i` give the same root
certificate, whatever the strip families. -/
theorem fitsRow_root_strips_eq (P : Packed) (q : Nat) (raw hits raw' hits' : Payload) (s s' : Strips) (i : Fin 3) (c : Nat)
    (hraw : ∀ n, n < 12 → max 1 (raw i n) = max 1 (raw' i n))
    (hhits : ∀ j, j < 24 → hits i j = hits' i j) :
    fitsRow P q (fromStrips q (rootFields raw hits) s) 0 i c =
      fitsRow P q (fromStrips q (rootFields raw' hits') s') 0 i c := by
  apply fitsRow_root_eq
  intro n hn
  simp only [fromStrips, if_pos hn, rootFields]
  by_cases h12 : n < 12
  · rw [if_pos h12, if_pos h12]
    exact hraw n h12
  · rw [if_neg h12, if_neg h12]
    exact hhits (n-12) (by omega)

#print axioms fitsRow_root_strips_eq
end Uniform2754.LightNumericBill
