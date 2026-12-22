import Uniform2754LightPriceDigits
import Uniform2754LightBillFold

/-! UNTESTED. At fixed n, sum the arrival-weighted lanes before applying
the menu. The same 24 values serve all first labels and the occupancy
powers are evaluated once per group. -/
namespace Uniform2754.LightPriceDigits
open Uniform2754.LightCost Uniform2754.LightBillFold

abbrev Lanes := Nat → Nat → Nat → Nat → Nat

def weighted (n : Nat) (T : Nat → Nat) (K : Nat → Nat → Nat → Nat) (g d : Nat) :=
  sumTo (fun e => if T e = 0 then 0 else T e * K e g d) (n+1)

def weightedPrice (q k x n y : Nat) (p : Nat → Nat → Nat) (T : Nat → Nat)
    (K : Nat → Nat → Nat → Nat) (a c : Nat) :=
  price q k x n y p (fun _ => weighted n T K) a c 0

def lanePass (D R q k x y a c : Nat) (p T : Nat → Nat → Nat) (K : Lanes) :=
  let f := fun n =>
    let j := min y (q-x-(k+n))
    weightedPrice q k x n j p (T n) (K n) a (if j = 0 then 0 else c)
  if k+x ≤ q then bill D R q k x f
  else D^q * R^(q-k) * f 0

#print axioms lanePass
end Uniform2754.LightPriceDigits
