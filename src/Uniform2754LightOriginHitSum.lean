import Uniform2754LightOriginSix

/-! UNTESTED. At the last slot all live tags read the same hit.
Combine the words before applying that hit. -/
namespace Uniform2754.LightOriginFold

def hitSum (hits : Nat → Nat) (W : Reader) (k s : Nat) (h : Bool) :=
  let g := 3*h.toNat + min s 2
  let w := W k s h
  if s = k then
    hits (4*g) * (if h then w 0 + w 1 + w 2 + w 3 else w 2 + w 3)
  else
    let term := fun t => hits (4*g+t) * w t
    if h then term 0 + term 1 + term 2 + term 3 else term 2 + term 3

theorem sixSide_hitSum (p : Nat → Nat → Nat) (hits : Nat → Nat) (W : Reader)
    (k s : Nat) (h : Bool) :
    let g := 3*h.toNat + min s 2
    sixSide p hits W k s h = hitSum hits W k s h * (p g 0 ^ s * p g 1 ^ (k-s)) := by
  have guard (z a : Nat) : (if z = 0 then 0 else z*a) = z*a := by
    by_cases hz : z = 0 <;> simp [hz]
  simp only [sixSide, guard]
  by_cases last : s = k
  · cases h <;> simp [hitSum, last, Nat.mul_add]
  · simp only [hitSum, if_neg last]

#print axioms sixSide_hitSum
end Uniform2754.LightOriginFold
