import Uniform2754LightCost
import Uniform2754LightSlotVec

/-! UNTESTED. Evaluate a weighted row with one packed product. The
weight of e early arrivals shifts that digit by q*e to degree (q+1)*n. -/
namespace Uniform2754.LightSlot
open Uniform2754.LightCost

def slotDot (q free y z ty tz spare scale n : Nat) (weight : Nat → Nat) : Nat :=
  let mass := slotMass free y z ty tz spare scale
  let R := 1 + mass 1 1 * sumTo weight (n+1)
  let word := mass R (R^(q+1))
  let weights := sumTo (fun e => weight e * R^(q*e)) (n+1)
  word * weights / R^((q+1)*n) % R

#print axioms slotDot
end Uniform2754.LightSlot
