import Uniform2754LightInteriorFee

/-! UNTESTED. The width-independent inputs of `interiorFee` as closed Init-only formulas: the lane index
`e + 4*(n-e)`, the unit denominator `4096`, the radix `1445`, the scale `2^24`, the cap `capFixed`
and the group price `priceFixed`. `interiorFixed inc sl wk wx` is then `interiorFee` with only the incoming
word, the sliced words and the first two window fields left as data. No Mathlib, no `sorry`. -/
namespace Uniform2754.LightInteriorFixed
open Uniform2754.LightInteriorFee

def laneFixed (n e : Nat) : Nat := e + 4*(n-e)

def capFixed (k : Nat) : Nat :=
  if k = 0 then 4 * 3999 * 2^144 / 10^15 + 1 else if k = 1 then 4 * 3999 * 2^144 / 10^14 + 1 else 0

def priceFixed (g : Nat) : Nat := (capFixed g * 2^20 + 3999) / 4000

def interiorFixed (inc : Nat → Nat) (sl : Nat → Nat → Nat → Nat → Nat) (wk wx : Nat) : Nat :=
  interiorFee 4096 1445 (2^24) priceFixed inc laneFixed sl wk wx

#print axioms interiorFixed
end Uniform2754.LightInteriorFixed
