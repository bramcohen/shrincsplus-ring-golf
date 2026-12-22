import Uniform2754LightBillFold

/-! UNTESTED. A tile fixes k and x. Arrivals omit the first tag and
prices omit the last count and tag. The reduced columns are ordered
as y,z,ty,tz,n,e for arrivals and y,tx,ty,n,e for prices. -/
namespace Uniform2754.LightCountBill
open Uniform2754.LightCost Uniform2754.LightBillFold

abbrev Counts := Nat → Nat → Nat → Nat → Nat → Nat → Nat
abbrev Prices := Nat → Nat → Nat → Nat → Nat → Nat

def pass (D R q k x y a c : Nat) (T : Nat → Nat → Nat) (W : Prices) :=
  let f := fun n => sumTo (fun e =>
    let v := T n e
    let j := min y (q-x-(k+n))
    if v = 0 then 0 else v * W j a (if j = 0 then 0 else c) n e) (n+1)
  if k+x ≤ q then bill D R q k x f
  else D^q * R^(q-k) * f 0

def gate (D R q scale k x : Nat) (p : Nat → Nat → Nat) (T : Counts)
    (W : Bool → Prices) (row : Nat → Nat) (y z a c d : Nat) (h : Bool) :=
  let g := 3*h.toNat + min k 2
  let v := scale * p g 0 ^ k * p g 1 ^ x * p g 2 ^ y * p g 3 ^ z * (2^24) ^ (q-k-x-y-z)
  let j := 64*g + (4+16*a+4*c+d-4)
  decide (v = 0 ∨ 999 * pass D R q k x y a c (T y z c d) (W h) ≤ row j * v)

def tile (D R q scale k x : Nat) (p : Nat → Nat → Nat) (T : Counts)
    (W : Bool → Prices) (row : Nat → Nat) :=
  (List.range (q-k-x+1)).all fun y =>
  (List.range (q-k-x-y+1)).all fun z =>
  (List.range (if x = 0 then 1 else 4)).all fun a =>
  (List.range (if y = 0 then 1 else 4)).all fun c =>
  (List.range (if z = 0 then 1 else 4)).all fun d =>
    let test := gate D R q scale k x p T W row y z a c d
    test false && test true

#print axioms tile
end Uniform2754.LightCountBill
