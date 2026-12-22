import Uniform2754LightIncomingFixed
import Uniform2754LightLiveFull

/-! UNTESTED. Init-only `incomingWord u b 3 w` for every stage `b`, extending `LightIncomingFixed` (which is
the case `b = 6`). The stage enters through the rate multiplier `denFixed u b / 4096` and the spare count
`numFixed u b`. `incomingGen u b wk wx wy wz wty wtz r` reads digit `r` of the capacity code in the capacity base.
No Mathlib, no `sorry`. -/
namespace Uniform2754.LightIncomingFixed
open Uniform2754.LightPriceDigits (denFixed)

def numFixed (u b : Nat) : Nat :=
  if b = 0 then 0 else if b ≤ 2 then u else if b = 3 then 2*u-1 else if b = 4 then 32*u-31 else 1

def partGen (rq a t E L : Nat) : Nat := 1 + enterF a 0 t * rq * E + enterF a 2 t * rq * L

def blockGen (rq nm wk wx wy wz wty wtz q E L : Nat) : Nat :=
  1^wk * 1^wx * paletteF (eraseF wty) wy (fun c => partGen rq 2 (trimF wty wtz 2 c) E L) *
    paletteF (eraseF wtz) wz (fun c => partGen rq 3 (trimF wty wtz 3 c) E L) *
    (1 + nm*E + nm*L)^(q-wk-wx-wy-wz)

def capBaseGen (rq nm wk wx wy wz wty wtz q : Nat) : Nat :=
  1 + blockGen rq nm wk wx wy wz wty wtz q 1 1

def capCodeGen (rq nm wk wx wy wz wty wtz q : Nat) : Nat :=
  let R := capBaseGen rq nm wk wx wy wz wty wtz q
  blockGen rq nm wk wx wy wz wty wtz q R (R^(q+1))

def incomingGen (u b wk wx wy wz wty wtz r : Nat) : Nat :=
  unpackAt (capBaseGen (denFixed u b / 4096) (numFixed u b) wk wx wy wz wty wtz 3)
    (capCodeGen (denFixed u b / 4096) (numFixed u b) wk wx wy wz wty wtz 3) r

#print axioms incomingGen
end Uniform2754.LightIncomingFixed
