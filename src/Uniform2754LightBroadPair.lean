import Uniform2754LightBroad
import Uniform2754LightModePair

/-! UNTESTED. The broad analogue of `LightModePair`: the two base sums of a broad quote are evaluated once and
shared by the tag pairs. `broadPairValues` gives the `true` and `false` sums, `broadQuotePair` and
`broadQuoteLow` the quotes for tags 2, 3 and 0, 1 through `quoteWith`, and `broadMatrixPair` and
`broadMatrixLow` sum them over the eight flag choices. The projections equal `broadQuoteN` and `broadMatrixN`
by `rfl`. No `sorry`. -/
namespace Uniform2754.LightMode
open Alias29.PairLite

def broadPairValues (u b : Nat) (n : Bool → Nat) (R T L : Nat) (i a c r : Bool) : Nat × Nat :=
  let m : Mask := fun j => if j.val=0 then i else if j.val=1 then a else if j.val=2 then c else r
  let g := fun v => baseSumN (fun k => freeAt u b k n v R m) T L
  (g true, g false)

def broadQuotePair (u b : Nat) (n : Bool → Nat) (R T L : Nat) (i seen a c r out : Bool) : Nat × Nat :=
  let g := broadPairValues u b n R T L i a c r
  (quoteWith i seen a c r out g.1 g.2 2, quoteWith i seen a c r out g.1 g.2 3)

def broadQuoteLow (u b : Nat) (n : Bool → Nat) (R T L : Nat) (i seen a c r out : Bool) : Nat × Nat :=
  let g := broadPairValues u b n R T L i a c r
  (quoteWith i seen a c r out g.1 g.2 0, quoteWith i seen a c r out g.1 g.2 1)

def broadMatrixPair (u b e l R T L : Nat) (i seen out : Bool) : Nat × Nat :=
  let n := fun a => if a then l else e
  let f := fun a c r => broadQuotePair u b n R T L i seen a c r out
  pairAdd (pairAdd (pairAdd (f true true true) (f true true false))
      (pairAdd (f true false true) (f true false false)))
    (pairAdd (pairAdd (f false true true) (f false true false))
      (pairAdd (f false false true) (f false false false)))

def broadMatrixLow (u b e l R T L : Nat) (i seen out : Bool) : Nat × Nat :=
  let n := fun a => if a then l else e
  let f := fun a c r => broadQuoteLow u b n R T L i seen a c r out
  pairAdd (pairAdd (pairAdd (f true true true) (f true true false))
      (pairAdd (f true false true) (f true false false)))
    (pairAdd (pairAdd (f false true true) (f false true false))
      (pairAdd (f false false true) (f false false false)))

theorem broadMatrixPair_fst (u b e l R T L : Nat) (i seen out : Bool) :
    (broadMatrixPair u b e l R T L i seen out).1 = broadMatrixN u b e l R T L i seen out 2 := rfl

theorem broadMatrixPair_snd (u b e l R T L : Nat) (i seen out : Bool) :
    (broadMatrixPair u b e l R T L i seen out).2 = broadMatrixN u b e l R T L i seen out 3 := rfl

theorem broadMatrixLow_fst (u b e l R T L : Nat) (i seen out : Bool) :
    (broadMatrixLow u b e l R T L i seen out).1 = broadMatrixN u b e l R T L i seen out 0 := rfl

theorem broadMatrixLow_snd (u b e l R T L : Nat) (i seen out : Bool) :
    (broadMatrixLow u b e l R T L i seen out).2 = broadMatrixN u b e l R T L i seen out 1 := rfl

#print axioms broadMatrixPair_fst
#print axioms broadMatrixPair_snd
#print axioms broadMatrixLow_fst
#print axioms broadMatrixLow_snd
end Uniform2754.LightMode
