import Uniform2754LightMode
import Uniform2754LightBroad
import Uniform2754LightInteriorFixed
import Uniform2754LightIncomingFixed

/-! UNTESTED. Init-only sliced word at `C = 5`, `b = 6`, no hybrid flags, and the full Init-only interior fee.
`slicedFixed wA bA k e l s t` reads digit `s` of digit `k` of the light matrix (modulus `2^512`) when
`e+l ≤ 5`, else of the broad matrix (modulus `2^768`); `wA` and `bA` are `widthAt (kindAt u 6)` and
`blockAt (kindAt u 6)`, the only per-width data. `interiorFull` is `interiorFixed` with the Init-only incoming
word and sliced word. No Mathlib, no `sorry`. -/
namespace Uniform2754.LightSlicedFixed
open Uniform2754.LightIncomingFixed Uniform2754.LightInteriorFixed

def slicedFixed (wA bA k e l s t : Nat) : Nat :=
  if e+l ≤ 5 then
    unpackAt (2^512) (unpackAt (2^14848)
      (Uniform2754.LightMode.modeMatrixN wA bA e l (2^512) (2^14848) (28-e-l) false false false t) k) s
  else
    unpackAt (2^768) (unpackAt (2^22272)
      (Uniform2754.LightMode.broadMatrixN wA bA e l (2^768) (2^22272) (28-e-l) false false false t) k) s

def interiorFull (wA bA wk wx wy wz wty wtz : Nat) : Nat :=
  interiorFixed (incomingFixed wk wx wy wz wty wtz) (fun e l s t => slicedFixed wA bA wk e l s t) wk wx

#print axioms interiorFull
end Uniform2754.LightSlicedFixed
