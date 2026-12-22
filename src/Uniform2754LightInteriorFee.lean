import Uniform2754LightCost

/-! UNTESTED. Init-only form of the load-three interior fee `threeInterior u w`. The window enters only through
its first two fields `wk`, `wx`; the counted words enter as data: `inc r` for `incomingWord u 6 3 w r`,
`lane n e` for `Reuse.lane 3 n e`, `sl e l s t` for the sliced word of tag `t`, `price g` for
`groupPrice (Lcap g)`, `d` for `den u 6`, `r` for `radix 6` and `Sv` for `S`. No Mathlib, no `sorry`. -/
namespace Uniform2754.LightInteriorFee
open Uniform2754.LightCost

def interiorBill (inc : Nat → Nat) (lane : Nat → Nat → Nat) (sl : Nat → Nat → Nat → Nat → Nat)
    (n s t : Nat) : Nat :=
  sumTo (fun e => inc (lane n e) * sl e (n-e) s t) (n+1)

def interiorRow (price : Nat → Nat) (Sv : Nat) (inc : Nat → Nat) (lane : Nat → Nat → Nat)
    (sl : Nat → Nat → Nat → Nat → Nat) (n s : Nat) : Nat :=
  (interiorBill inc lane sl n s 0 + interiorBill inc lane sl n s 1 +
    interiorBill inc lane sl n s 2 + interiorBill inc lane sl n s 3) * (price (min s 2) * Sv^3)

def interiorCost (d r Sv : Nat) (price : Nat → Nat) (inc : Nat → Nat) (lane : Nat → Nat → Nat)
    (sl : Nat → Nat → Nat → Nat → Nat) (wk wx n : Nat) : Nat :=
  if wk + wx + n ≤ 3 then
    d^(3-n) * (16*r)^(3-(wk+n)) * sumTo (interiorRow price Sv inc lane sl n) (min 2 (wk+n+1))
  else 0

def interiorFee (d r Sv : Nat) (price : Nat → Nat) (inc : Nat → Nat) (lane : Nat → Nat → Nat)
    (sl : Nat → Nat → Nat → Nat → Nat) (wk wx : Nat) : Nat :=
  sumTo (interiorCost d r Sv price inc lane sl wk wx) 4

#print axioms interiorFee
end Uniform2754.LightInteriorFee
