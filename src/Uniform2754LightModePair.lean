import Uniform2754LightMode

/-! UNTESTED. Share the two gathered outputs (`true` and `false`) of a quote between tags. `quoteWith` is the
quote formula in terms of the two gathered values, `modeQuotePair` evaluates them once and returns the quotes
for tags 2 and 3, `modeQuoteLow` for tags 0 and 1, and `modeMatrixPair`, `modeMatrixLow` sum them over the
eight flag choices. The projections are `modeQuoteN` and `modeMatrixN` (`modeQuotePair_fst` and the like).
No `sorry`. -/
namespace Uniform2754.LightMode
open Alias29.PairLite

def quoteWith (i seen a c r out : Bool) (gt gf tag : Nat) : Nat :=
  if seen || a || c || r || out then
    if i || a || c || r then 2*gt*(if 3=tag then 1 else 0) + (gf-gt)*(if 2=tag then 1 else 0)
    else 8*gt*(if 0=tag then 1 else 0) + 4*(gf-gt)*(if 1=tag then 1 else 0)
  else 0

def gatheredPair (u b : Nat) (n : Bool → Nat) (R T L : Nat) (i a c r out : Bool) : Nat × Nat :=
  let m : Mask := fun j => if j.val=0 then i else if j.val=1 then a else if j.val=2 then c else r
  let d : Mask := fun j => if j.val=0 then a else if j.val=1 then c else if j.val=2 then r else out
  (gathered u b n true R T L m d, gathered u b n false R T L m d)

theorem modeQuoteN_with (u b : Nat) (n : Bool → Nat) (R T L : Nat) (i seen a c r out : Bool) (tag : Nat) :
    modeQuoteN u b n R T L i seen a c r out tag =
      quoteWith i seen a c r out (gatheredPair u b n R T L i a c r out).1
        (gatheredPair u b n R T L i a c r out).2 tag := rfl

def modeQuotePair (u b : Nat) (n : Bool → Nat) (R T L : Nat) (i seen a c r out : Bool) : Nat × Nat :=
  let g := gatheredPair u b n R T L i a c r out
  (quoteWith i seen a c r out g.1 g.2 2, quoteWith i seen a c r out g.1 g.2 3)

def modeQuoteLow (u b : Nat) (n : Bool → Nat) (R T L : Nat) (i seen a c r out : Bool) : Nat × Nat :=
  let g := gatheredPair u b n R T L i a c r out
  (quoteWith i seen a c r out g.1 g.2 0, quoteWith i seen a c r out g.1 g.2 1)

def pairAdd (x y : Nat × Nat) : Nat × Nat := (x.1 + y.1, x.2 + y.2)

def modeMatrixPair (u b e l R T L : Nat) (i seen out : Bool) : Nat × Nat :=
  let n := fun a => if a then l else e
  let f := fun a c r => modeQuotePair u b n R T L i seen a c r out
  pairAdd (pairAdd (pairAdd (f true true true) (f true true false))
      (pairAdd (f true false true) (f true false false)))
    (pairAdd (pairAdd (f false true true) (f false true false))
      (pairAdd (f false false true) (f false false false)))

def modeMatrixLow (u b e l R T L : Nat) (i seen out : Bool) : Nat × Nat :=
  let n := fun a => if a then l else e
  let f := fun a c r => modeQuoteLow u b n R T L i seen a c r out
  pairAdd (pairAdd (pairAdd (f true true true) (f true true false))
      (pairAdd (f true false true) (f true false false)))
    (pairAdd (pairAdd (f false true true) (f false true false))
      (pairAdd (f false false true) (f false false false)))

theorem modeQuotePair_fst (u b : Nat) (n : Bool → Nat) (R T L : Nat) (i seen a c r out : Bool) :
    (modeQuotePair u b n R T L i seen a c r out).1 = modeQuoteN u b n R T L i seen a c r out 2 := rfl

theorem modeQuotePair_snd (u b : Nat) (n : Bool → Nat) (R T L : Nat) (i seen a c r out : Bool) :
    (modeQuotePair u b n R T L i seen a c r out).2 = modeQuoteN u b n R T L i seen a c r out 3 := rfl

theorem modeQuoteLow_fst (u b : Nat) (n : Bool → Nat) (R T L : Nat) (i seen a c r out : Bool) :
    (modeQuoteLow u b n R T L i seen a c r out).1 = modeQuoteN u b n R T L i seen a c r out 0 := rfl

theorem modeQuoteLow_snd (u b : Nat) (n : Bool → Nat) (R T L : Nat) (i seen a c r out : Bool) :
    (modeQuoteLow u b n R T L i seen a c r out).2 = modeQuoteN u b n R T L i seen a c r out 1 := rfl

theorem modeMatrixPair_fst (u b e l R T L : Nat) (i seen out : Bool) :
    (modeMatrixPair u b e l R T L i seen out).1 = modeMatrixN u b e l R T L i seen out 2 := rfl

theorem modeMatrixPair_snd (u b e l R T L : Nat) (i seen out : Bool) :
    (modeMatrixPair u b e l R T L i seen out).2 = modeMatrixN u b e l R T L i seen out 3 := rfl

theorem modeMatrixLow_fst (u b e l R T L : Nat) (i seen out : Bool) :
    (modeMatrixLow u b e l R T L i seen out).1 = modeMatrixN u b e l R T L i seen out 0 := rfl

theorem modeMatrixLow_snd (u b e l R T L : Nat) (i seen out : Bool) :
    (modeMatrixLow u b e l R T L i seen out).2 = modeMatrixN u b e l R T L i seen out 1 := rfl

#print axioms modeMatrixPair_fst
#print axioms modeMatrixPair_snd
#print axioms modeMatrixLow_fst
#print axioms modeMatrixLow_snd
end Uniform2754.LightMode
