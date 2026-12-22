import Uniform2754LightCostSwap
import Uniform2754LightBillFold

/-! UNTESTED. The division-free sparse pass `foldedSparse` as a flat function on naturals. `foldedFlat D R q k x inc sl price`
is `LightBillFold.bill D R q k x f` with `f n = sumTo (fun e => inc (e+(q+1)*(n-e)) * eWeight k n sl (price n) e) (n+1)`
when `k+x ≤ q`, else `0`. The incoming word `inc`, the sliced word `sl e l s hb t` and the price `price n hb s hit`
are the only data; the stage enters through `D` and `R`. No Mathlib import of ours, no `sorry`. -/
namespace Uniform2754.LightCost
open Uniform2754.LightBillFold

def foldedFlat (D R q k x : Nat) (inc : Nat → Nat) (sl : Nat → Nat → Nat → Nat → Nat → Nat)
    (price : Nat → Nat → Nat → Nat → Nat) : Nat :=
  let f := fun n => sumTo (fun e => inc (e + (q+1)*(n-e)) * eWeight k n sl (price n) e) (n+1)
  if k + x ≤ q then bill D R q k x f else 0

#print axioms foldedFlat
end Uniform2754.LightCost
