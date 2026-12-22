import Uniform2754LightOriginFold

/-! UNTESTED. At each pair of counts the unpaid side uses only tags
two and three. Each side has a single occupancy factor for all tags. -/
namespace Uniform2754.LightOriginFold
open Uniform2754.LightCost

abbrev Reader := Nat → Nat → Bool → Nat → Nat

def sixSide (p : Nat → Nat → Nat) (hits : Nat → Nat) (W : Reader)
    (k s : Nat) (h : Bool) :=
  let g := 3*h.toNat + min s 2
  let term := fun t => hits (4*g + if s = k then 0 else t) * W k s h t
  let z := if h then term 0 + term 1 + term 2 + term 3 else term 2 + term 3
  if z = 0 then 0 else z * (p g 0 ^ s * p g 1 ^ (k-s))

def sixRow (p : Nat → Nat → Nat) (hits : Nat → Nat) (W : Reader) (k : Nat) :=
  sumTo (fun s => sixSide p hits W k s false + sixSide p hits W k s true) (k+1)

def sixCore (q u R : Nat) (p : Nat → Nat → Nat) (hits : Nat → Nat) (W : Reader) :=
  total q ((u-1)*R*(2^24)+1) (sixRow p hits W)

#print axioms sixCore
end Uniform2754.LightOriginFold
