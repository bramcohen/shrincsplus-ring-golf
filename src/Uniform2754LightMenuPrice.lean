import Uniform2754LightFoldedStage

/-! UNTESTED. The menu price `P q p h true w` and the full-step price of `foldedSparse` as Init-only functions of the window
fields. `menuP q p hb wk wx wy wz wtx wty wtz` multiplies the menu entries `a (4+16*wtx+4*wty+wtz)`, `a 0^wk`, `a 1^wx`, `a 2^wy`,
`a 3^wz` and `(2^24)^(q-wk-wx-wy-wz)` for the group `a = p (3*hb + min wk 2)`. `stepPrice q p wk wx wy wz wtx wty wtz n hb s hit`
is the price of the full step (`s` skipped, `hit` the tag): the menu is the only data. No Mathlib, no `sorry`. -/
namespace Uniform2754.LightCost

def menuP (q : Nat) (p : Nat → Nat → Nat) (hb : Bool) (wk wx wy wz wtx wty wtz : Nat) : Nat :=
  let a := p (3 * hb.toNat + min wk 2)
  a (4 + 16*wtx + 4*wty + wtz) * a 0 ^ wk * a 1 ^ wx * a 2 ^ wy * a 3 ^ wz *
    (2^24) ^ (q-wk-wx-wy-wz)

def stepPrice (q : Nat) (p : Nat → Nat → Nat) (wk wx wy wz wtx wty wtz : Nat)
    (n hb s hit : Nat) : Nat :=
  let rem := min wy (q-wx-(wk+n))
  menuP q p (decide (hb = 1)) s ((wk+n)-s) wx rem hit wtx (if rem = 0 then 0 else wty)

#print axioms stepPrice
end Uniform2754.LightCost
