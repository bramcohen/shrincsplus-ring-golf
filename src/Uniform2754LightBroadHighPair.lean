import Uniform2754LightBroadLowPair

/-! UNTESTED. Fold both high tags together over the active masks.
Each mask uses the same two shifted fields for the difference and double. -/
namespace Uniform2754.LightMode

def broadHighQuote (u b e l R bits L : Nat) (i a c r : Bool) : Nat × Nat :=
  if i || a || c || r then
    let g := broadField u b e l R bits L i a c r
    let t := g true
    (g false-t, 2*t)
  else (0,0)

theorem broadHighQuote_eq (u b e l R bits L : Nat) (i a c r : Bool) :
    broadHighQuote u b e l R bits L i a c r =
      let f := broadQuoteN u b (fun s => if s then l else e) R (2^bits) L i true a c r false
      (f 2, f 3) := by
  cases live : (i || a || c || r) <;>
    simp only [broadHighQuote, broadField, shiftSumN_eq, broadQuoteN, live] <;> simp

private def addBroadPair (x y : Nat × Nat) := (x.1+y.1, x.2+y.2)

def broadHighPair (u b e l R bits L : Nat) (i : Bool) : Nat × Nat :=
  let f := broadHighQuote u b e l R bits L i
  addBroadPair
    (addBroadPair (addBroadPair (f true true true) (f true true false))
      (addBroadPair (f true false true) (f true false false)))
    (addBroadPair (addBroadPair (f false true true) (f false true false))
      (addBroadPair (f false false true) (f false false false)))

theorem broadHighPair_eq (u b e l R bits L : Nat) (i : Bool) :
    broadHighPair u b e l R bits L i =
      (broadMatrixN u b e l R (2^bits) L i true false 2,
       broadMatrixN u b e l R (2^bits) L i true false 3) := by
  simp only [broadHighPair, addBroadPair, broadHighQuote_eq, broadMatrixN]

#print axioms broadHighPair_eq
end Uniform2754.LightMode
