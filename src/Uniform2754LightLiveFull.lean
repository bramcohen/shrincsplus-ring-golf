import Uniform2754LightLiveEnds
import Uniform2754LightLiveLast

/-! UNTESTED. Init-only form of the full numeric stock tile. `denFixed u b` and `radixFixed b` are the closed
unit denominator and radix; `liveFull u q k x adv ..` composes the four live checks of `LiveLast` and `LiveEnds`
(stage 7 by `liveLastTile`, the four middle stages by `liveTile`, the tail by `liveTailBand`, the root by
`liveRootBand`) with those inputs. The per-stage data are plain functions of the stage `b`: `base b`, `stock b`,
`view b`, `lanes b`, `tag m`, and `adv b` for the advance unit. No Mathlib, no `sorry`. -/
namespace Uniform2754.LightPriceDigits
open Uniform2754.LightBillFold Uniform2754.LightCountBill

def denFixed (u b : Nat) : Nat :=
  if b ≤ 2 then 4096*(u-1) else if b = 3 then 8192*(u-1) else if b = 4 then 131072*(u-1) else 4096

def radixFixed (b : Nat) : Nat := if b < 2 then 255 else if b < 8 then 1445 else 2025

def liveFull (u q k x : Nat) (adv : Nat → Nat)
    (lastBase : Nat → Nat → Nat)
    (lastValue : Bool → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) (lastRow : Nat → Nat)
    (base stock : Nat → Nat → Nat → Nat) (view : Nat → Counts) (lanes : Nat → Bool → Lanes)
    (tag : Nat → Nat → Nat) (slots extra hits : Nat → Nat) : Bool :=
  liveLastTile q (4000 * 2^144) k x lastBase lastValue lastRow &&
  ((List.range 4).all fun m =>
    liveTile (denFixed u (7-(m+1))) (16*radixFixed (7-(m+1))) q (1000 * adv (7-(m+1))) k x
      (base (m+1)) (stock (7-(m+1))) (view (7-(m+1))) (lanes (7-(m+1))) (tag (m+1))) &&
  (liveTailBand (denFixed u 2) (16*radixFixed 2) q (1000 * adv 2) k x (base 5) (stock 2)
      (view 2) (lanes 2) slots extra &&
    liveRootBand (denFixed u 1) (16*radixFixed 1) q (1000 * adv 1) k x (base 6) (stock 1)
      (view 1) (lanes 1) hits)

#print axioms liveFull
end Uniform2754.LightPriceDigits
