import Uniform2754LightLiveFull

/-! UNTESTED. Init-only advance unit `advanceFixed u b q R = den^q * (8 * (16*radix b)^(q+1) * R)`, and
`liveFullFixed`, the full live tile of `LiveFull` with the advance units `advanceFixed u b q 1`. Only the stage
data stays as arguments. No Mathlib, no `sorry`. -/
namespace Uniform2754.LightPriceDigits
open Uniform2754.LightBillFold Uniform2754.LightCountBill

def advanceFixed (u b q R : Nat) : Nat :=
  (denFixed u b)^q * (8 * (16 * radixFixed b)^(q+1) * R)

def liveFullFixed (u q k x : Nat) (lastBase : Nat → Nat → Nat)
    (lastValue : Bool → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) (lastRow : Nat → Nat)
    (base stock : Nat → Nat → Nat → Nat) (view : Nat → Counts) (lanes : Nat → Bool → Lanes)
    (tag : Nat → Nat → Nat) (slots extra hits : Nat → Nat) : Bool :=
  liveFull u q k x (fun b => advanceFixed u b q 1) lastBase lastValue lastRow base stock view lanes tag
    slots extra hits

#print axioms liveFullFixed
end Uniform2754.LightPriceDigits
