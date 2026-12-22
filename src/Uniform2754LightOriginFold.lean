import Uniform2754LightSplitPrefix

/-! UNTESTED. Keep the current binomial coefficient and the accumulated
root numerator. Advancing one origin multiplies the previous sum by u-1. -/
namespace Uniform2754.LightOriginFold
open Uniform2754.LightPriceDigits

def step (q u : Nat) (f : Nat → Nat) : Nat → Nat × Nat
  | 0 => (1, f 0)
  | k+1 =>
    let z := step q u f k
    let c := z.1 * (q-k) / (k+1)
    (c, z.2 * (u-1) + c * f (k+1))

def total (q u : Nat) (f : Nat → Nat) := (step q u f q).2

def fromLanes (q u D R : Nat) (p : Nat → Nat → Nat)
    (data : Nat → Nat → Nat → Nat) (K : Nat → Lanes) :=
  total q u (fun k => splitPass D R q k 0 0 0 0 p (data k) (K k))

#print axioms total
end Uniform2754.LightOriginFold
