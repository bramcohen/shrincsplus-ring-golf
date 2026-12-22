import Uniform2754LightPriceDigits

/-! UNTESTED. Test the group subtotal before computing either occupancy power.
Apply the common binary scale by shifting the combined subtotal. -/
namespace Uniform2754.LightPriceDigits
open Uniform2754.LightCost

def liveGroup (v : Nat) (p : Nat → Nat) (x y : Nat) :=
  if v = 0 then 0 else v * (p 2 ^ x * p 3 ^ y)

theorem liveGroup_eq (v : Nat) (p : Nat → Nat) (x y : Nat) :
    liveGroup v p x y = v * (p 2 ^ x * p 3 ^ y) := by
  by_cases h : v = 0 <;> simp [liveGroup, h]

def livePrice (q k x n y : Nat) (p : Nat → Nat → Nat) (K : Nat → Nat → Nat → Nat)
    (a c e : Nat) :=
  sumTo (fun g =>
    liveGroup (sumTo (fun d =>
      let v := K e g d
      if v = 0 then 0 else p g (4+16*d+4*a+c) * v) 4) (p g) x y) 6 <<<
      (24 * (q-k-x-n-y))

theorem livePrice_eq (q k x n y : Nat) (p : Nat → Nat → Nat) (K : Nat → Nat → Nat → Nat)
    (a c e : Nat) :
    livePrice q k x n y p K a c e = price q k x n y p K a c e := by
  simp only [livePrice, liveGroup_eq, Nat.shiftLeft_eq, Nat.pow_mul, price]

#print axioms livePrice_eq
end Uniform2754.LightPriceDigits
