import Uniform2754LightLivePrice
import Uniform2754LightWeightedLanes
import Uniform2754LightCountBill

/-! UNTESTED. Compute both scales outside the three label loops.
The numeric tile consumes only the lanes for the current k. -/
namespace Uniform2754.LightPriceDigits
open Uniform2754.LightBillFold Uniform2754.LightCountBill

def livePass (D R q k x y a c : Nat) (p T : Nat → Nat → Nat) (K : Lanes) :=
  let f := fun n =>
    let j := min y (q-x-(k+n))
    livePrice q k x n j p (fun _ => weighted n (T n) (K n)) a (if j = 0 then 0 else c) 0
  if k+x ≤ q then bill D R q k x f
  else D^q * R^(q-k) * f 0

theorem livePass_eq (D R q k x y a c : Nat) (p T : Nat → Nat → Nat) (K : Lanes) :
    livePass D R q k x y a c p T K = lanePass D R q k x y a c p T K := by
  simp only [livePass, lanePass, livePrice_eq, weightedPrice]

def liveScale (q scale k x y z : Nat) (p : Nat → Nat → Nat) (h : Bool) :=
  let g := 3*h.toNat + min k 2
  (scale * p g 0 ^ k * p g 1 ^ x * p g 2 ^ y * p g 3 ^ z) <<< (24 * (q-k-x-y-z))

def liveGate (D R q k x y z : Nat) (prev : Nat → Nat → Nat) (T : Counts)
    (K : Bool → Lanes) (row : Nat → Nat) (a c d : Nat) (h : Bool) (v : Nat) :=
  let g := 3*h.toNat + min k 2
  let j := 64*g + (4+16*a+4*c+d-4)
  decide (v = 0 ∨ 999 * livePass D R q k x y a c prev (T y z c d) (K h) ≤ row j * v)

def liveTile (D R q scale k x : Nat) (p prev : Nat → Nat → Nat) (T : Counts)
    (K : Bool → Lanes) (row : Nat → Nat) :=
  (List.range (q-k-x+1)).all fun y =>
  (List.range (q-k-x-y+1)).all fun z =>
    let lo := liveScale q scale k x y z p false
    let hi := liveScale q scale k x y z p true
    (List.range (if x = 0 then 1 else 4)).all fun a =>
    (List.range (if y = 0 then 1 else 4)).all fun c =>
    (List.range (if z = 0 then 1 else 4)).all fun d =>
      let test := liveGate D R q k x y z prev T K row a c d
      test false lo && test true hi

#print axioms livePass_eq
end Uniform2754.LightPriceDigits
