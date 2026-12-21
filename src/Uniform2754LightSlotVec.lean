/-! UNTESTED. Pack all slot counts in one natural. The radix exceeds the
sum of coefficients. The two coordinates count total and early arrivals. -/
namespace Uniform2754.LightSlot

def slotRate (a s t : Nat) : Nat :=
  if a ≤ 1 then 0
  else if a = 2 then (if s < 2 ∧ t ≠ 4 then 0 else 2*t)
  else if a = 3 then (if s < 2 then 2*t else 2)
  else 1

def slotPalette (t n : Nat) (F : Nat → Nat) : Nat :=
  let u := min t n
  let o := if t = 2 then 1 else 0
  F 1 ^ (n-u) * (F 2 ^ (u-o) * F 4 ^ o)

def slotMass (free y z ty tz spare scale E L : Nat) : Nat :=
  let part := fun (a c : Nat) =>
    let t := if (a=2 ∧ ty=3 ∨ a=3 ∧ tz=3) ∧ c=2 then 1 else c
    1 + slotRate a 0 t * scale * E + slotRate a 2 t * scale * L
  slotPalette (if ty=3 then 2 else ty) y (part 2) *
    slotPalette (if tz=3 then 2 else tz) z (part 3) *
    (1 + spare * E + spare * L)^free

def slotVec (q free y z ty tz spare scale : Nat) : Nat → Nat → Nat :=
  let mass := slotMass free y z ty tz spare scale
  let R := 1 + mass 1 1
  let word := mass R (R^(q+1))
  fun n e => word / R^(e+(q+1)*(n-e)) % R

#print axioms slotVec
end Uniform2754.LightSlot
