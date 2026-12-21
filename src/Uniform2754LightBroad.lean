import Alias29ContactsPairGather
/-!
UNTESTED (not built by the author).

Light copy of the broad matrix generator `broadQuote` / `broadMatrix` (Uniform2754ChainRadiusProofJointShiftBroadKernel),
on the light chain `Alias29.PairLite.freeAt` that has no Mathlib import: the wide variant (modulus `2^768`) that the
sliced word uses when the two new-contact counts exceed the hybrid cut.  A check module imports this file only and
states `broadMatrixN u b e l R T L i seen out tag = literal`; `Uniform2754LightBroadMatrix` proves that the heavy
`broadMatrix` is this function.
-/
namespace Uniform2754.LightMode
open Alias29.PairLite

def baseSumN (f : Nat → Nat) (T : Nat) : Nat → Nat
  | 0 => f 0
  | k+1 => baseSumN f T k + f (k+1) * T^(k+1)

def broadQuoteN (u b : Nat) (n : Bool → Nat) (R T L : Nat) (i seen a c r out : Bool) (tag : Nat) : Nat :=
  let m : Mask := fun j => if j.val=0 then i else if j.val=1 then a else if j.val=2 then c else r
  let g := fun v => baseSumN (fun k => freeAt u b k n v R m) T L
  if seen || a || c || r || out then
    if i || a || c || r then 2*g true*(if 3=tag then 1 else 0) + (g false-g true)*(if 2=tag then 1 else 0)
    else 8*g true*(if 0=tag then 1 else 0) + 4*(g false-g true)*(if 1=tag then 1 else 0)
  else 0

def broadMatrixN (u b e l : Nat) (R T L : Nat) (i seen out : Bool) (tag : Nat) : Nat :=
  let n := fun a => if a then l else e
  let f := fun a c r => broadQuoteN u b n R T L i seen a c r out tag
  f true true true + f true true false + (f true false true + f true false false) +
    (f false true true + f false true false + (f false false true + f false false false))

#print axioms broadMatrixN

end Uniform2754.LightMode
