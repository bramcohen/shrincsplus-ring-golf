import Uniform2754LightSlicedFixed

/-! UNTESTED. Init-only `slicedWord 5 u b` for every stage `b` and every flag triple. `kindF u b` is the kind of
stage `b` (`0`, then `1 2 3` by width at `b = 1`, then `4` for `b < 8`, else `5`), `widthF` and `blockF` its
width parameter and block. `slicedGen wA bA i j h k e l s t` is `slicedFixed` with the flags free, and
`slicedStage u b ..` fixes `wA` and `bA` from the stage. No Mathlib, no `sorry`. -/
namespace Uniform2754.LightSlicedFixed
open Uniform2754.LightIncomingFixed

def kindF (u b : Nat) : Nat :=
  if b = 0 then 0 else if b = 1 then (if u = 16 then 1 else if u = 32 then 2 else 3)
  else if b < 8 then 4 else 5

def widthF (a : Nat) : Nat := if a = 2 then 32 else if a = 3 then 64 else 16

def blockF (a : Nat) : Nat := if a = 0 then 0 else if a = 4 then 2 else if a = 5 then 9 else 1

def slicedGen (wA bA : Nat) (i j h : Bool) (k e l s t : Nat) : Nat :=
  if e+l ≤ 5 then
    unpackAt (2^512) (unpackAt (2^14848)
      (Uniform2754.LightMode.modeMatrixN wA bA e l (2^512) (2^14848) (28-e-l) i j h t) k) s
  else
    unpackAt (2^768) (unpackAt (2^22272)
      (Uniform2754.LightMode.broadMatrixN wA bA e l (2^768) (2^22272) (28-e-l) i j h t) k) s

def slicedStage (u b : Nat) (i j h : Bool) (k e l s t : Nat) : Nat :=
  slicedGen (widthF (kindF u b)) (blockF (kindF u b)) i j h k e l s t

#print axioms slicedStage
end Uniform2754.LightSlicedFixed
