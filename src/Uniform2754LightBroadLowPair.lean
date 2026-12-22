import Uniform2754LightBroadShift

/-! UNTESTED. Only the empty mask contributes to the two low broad tags.
Reuse the shifted true coefficient in both entries. -/
namespace Uniform2754.LightMode
open Alias29.PairLite

def broadField (u b e l R bits L : Nat) (i a c r v : Bool) : Nat :=
  let m : Mask := fun j => if j.val=0 then i else if j.val=1 then a else if j.val=2 then c else r
  shiftSumN (fun k => freeAt u b k (fun s => if s then l else e) v R m) bits L

def broadLowPair (u b e l R bits L : Nat) : Nat × Nat :=
  let g := broadField u b e l R bits L false false false false
  let t := g true
  (8*t, 4*(g false-t))

theorem broadLowPair_eq (u b e l R bits L : Nat) :
    broadLowPair u b e l R bits L =
      (broadMatrixN u b e l R (2^bits) L false true false 0,
       broadMatrixN u b e l R (2^bits) L false true false 1) := by
  simp [broadLowPair, broadField, shiftSumN_eq, broadMatrixN, broadQuoteN]

#print axioms broadLowPair_eq
end Uniform2754.LightMode
