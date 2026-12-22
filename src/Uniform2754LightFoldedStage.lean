import Uniform2754LightFoldedFlat
import Uniform2754LightIncomingGen
import Uniform2754LightSlicedGen
import Uniform2754LightLiveFull

/-! UNTESTED. The load-three division-free sparse pass `foldedSparse u b 3 p i j w` as an Init-only function of the stage `b`,
the flags `i j`, the six window fields and the menu price. `foldedStage u b i j wk wx wy wz wty wtz price` is
`foldedFlat` with `D = denFixed u b`, `R = 16*radixFixed b`, `incomingGen` and `slicedStage`. The menu price
`price n hb s hit` is the only data. No Mathlib, no `sorry`. -/
namespace Uniform2754.LightCost
open Uniform2754.LightIncomingFixed Uniform2754.LightSlicedFixed
open Uniform2754.LightPriceDigits (denFixed radixFixed)

def foldedStage (u b : Nat) (i j : Bool) (wk wx wy wz wty wtz : Nat)
    (price : Nat → Nat → Nat → Nat → Nat) : Nat :=
  foldedFlat (denFixed u b) (16*radixFixed b) 3 wk wx (incomingGen u b wk wx wy wz wty wtz)
    (fun e l s hb t => slicedStage u b i j (decide (hb = 1)) wk e l s (t % 4)) price

#print axioms foldedStage
end Uniform2754.LightCost
