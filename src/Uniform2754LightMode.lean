import Alias29ContactsPairGather
/-!
UNTESTED (not built by the author).

Light copy of the matrix generator `modeQuote` / `modeMatrix` (Uniform2754ChainRadiusProofJointShiftModeKernel),
on the light chain `Alias29.PairLite.gathered` that has no Mathlib import.  A check module imports this file only and
states `modeMatrixN u b e l R T L i seen out tag = literal`; `Uniform2754LightModeMatrix` proves that the heavy
`modeClass` is this function, by unfolding.
-/
namespace Uniform2754.LightMode
open Alias29.PairLite

def modeQuoteN (u b : Nat) (n : Bool → Nat) (R T L : Nat) (i seen a c r out : Bool) (tag : Nat) : Nat :=
  let m : Mask := fun j => if j.val=0 then i else if j.val=1 then a else if j.val=2 then c else r
  let d : Mask := fun j => if j.val=0 then a else if j.val=1 then c else if j.val=2 then r else out
  let g := fun v => gathered u b n v R T L m d
  if seen || a || c || r || out then
    if i || a || c || r then 2*g true*(if 3=tag then 1 else 0) + (g false-g true)*(if 2=tag then 1 else 0)
    else 8*g true*(if 0=tag then 1 else 0) + 4*(g false-g true)*(if 1=tag then 1 else 0)
  else 0

def modeMatrixN (u b e l : Nat) (R T L : Nat) (i seen out : Bool) (tag : Nat) : Nat :=
  let n := fun a => if a then l else e
  let f := fun a c r => modeQuoteN u b n R T L i seen a c r out tag
  f true true true + f true true false + (f true false true + f true false false) +
    (f false true true + f false true false + (f false false true + f false false false))

#print axioms modeMatrixN

end Uniform2754.LightMode
