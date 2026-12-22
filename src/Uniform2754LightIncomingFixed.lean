/-! UNTESTED. Init-only closed form of `incomingWord u 6 3 w`. At `b = 6` the unit denominator is `4096`
and `num = 1`, so the capacity block no longer depends on the width `u`. The window enters only through
its fields `k x y z ty tz`. `capBaseFixed` and `capCodeFixed` are the capacity base and code at `q = 3`,
`incomingFixed` reads a digit of the code in that base. No import, no Mathlib, no `sorry`. -/
namespace Uniform2754.LightIncomingFixed

def enterF (a s t : Nat) : Nat :=
  if a ≤ 1 then 0
  else if a = 2 then (if s < 2 ∧ t ≠ 4 then 0 else 2*t)
  else if a = 3 then (if s < 2 then 2*t else 2)
  else 1

def paletteF (t n : Nat) (F : Nat → Nat) : Nat :=
  let u := min t n
  let o := if t = 2 then 1 else 0
  F 1 ^ (n-u) * (F 2 ^ (u-o) * F 4 ^ o)

def eraseF (t : Nat) : Nat := if t = 3 then 2 else t

def trimF (wty wtz a c : Nat) : Nat :=
  if (a = 2 ∧ wty = 3 ∨ a = 3 ∧ wtz = 3) ∧ c = 2 then 1 else c

def partF (a t E L : Nat) : Nat := 1 + enterF a 0 t * E + enterF a 2 t * L

def blockFixed (wk wx wy wz wty wtz q E L : Nat) : Nat :=
  1^wk * 1^wx * paletteF (eraseF wty) wy (fun c => partF 2 (trimF wty wtz 2 c) E L) *
    paletteF (eraseF wtz) wz (fun c => partF 3 (trimF wty wtz 3 c) E L) *
    (1 + E + L)^(q-wk-wx-wy-wz)

def capBaseFixed (wk wx wy wz wty wtz q : Nat) : Nat :=
  1 + blockFixed wk wx wy wz wty wtz q 1 1

def capCodeFixed (wk wx wy wz wty wtz q : Nat) : Nat :=
  let R := capBaseFixed wk wx wy wz wty wtz q
  blockFixed wk wx wy wz wty wtz q R (R^(q+1))

def unpackAt (R : Nat) : Nat → Nat → Nat
  | z, 0 => z % R
  | z, n+1 => unpackAt R (z/R) n

def incomingFixed (wk wx wy wz wty wtz r : Nat) : Nat :=
  unpackAt (capBaseFixed wk wx wy wz wty wtz 3) (capCodeFixed wk wx wy wz wty wtz 3) r

#print axioms incomingFixed
end Uniform2754.LightIncomingFixed
