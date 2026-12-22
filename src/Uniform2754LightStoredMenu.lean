import Uniform2754LightMenuPrice
import Uniform2754LightInteriorFixed

/-! UNTESTED. The stored menu of load three as an Init-only function. At stage `m = 0` it is the group menu (`2^24` for the four
slope columns, `priceFixed g` for the group price); at stage `m ≥ 1` it is `max 1 (base m g j)` for `j < 4` and the stored tag
entry `tag (m-1) g (j-4)` beyond. `base m g j` and `tag m g j` are the only data. No Mathlib, no `sorry`. -/
namespace Uniform2754.LightInteriorFixed

def storedMenu (base : Nat → Nat → Nat → Nat) (tag : Nat → Nat → Nat → Nat) (m g j : Nat) : Nat :=
  if m = 0 then (if j < 4 then 2^24 else priceFixed g)
  else if j < 4 then max 1 (base m g j) else tag (m-1) g (j-4)

#print axioms storedMenu
end Uniform2754.LightInteriorFixed
