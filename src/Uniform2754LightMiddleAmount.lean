import Uniform2754LightSixAmount
import Uniform2754LightStoredMenu

/-! UNTESTED. The stored numerator of stages one to five of load three as one Init-only function. `middleAmount u b ord wild base tag`
is `sixAmount 3 ord wild` with the fee `foldedStage u b false false k x y z c t` at the menu `storedMenu base tag (6-b)`
and the full-step price of the window `(k,x,y,z,a,c,t)`. The ordinary and wild counts, the bases and the tags are the only data.
No Mathlib, no `sorry`. -/
namespace Uniform2754.LightInteriorFixed
open Uniform2754.LightCost Uniform2754.LightSixAmount

def middleAmount (u b : Nat) (ord : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) (wild : Nat → Nat)
    (base tag : Nat → Nat → Nat → Nat) : Nat :=
  sixAmount 3 ord wild (fun k x y z a c t =>
    foldedStage u b false false k x y z c t (stepPrice 3 (storedMenu base tag (6-b)) k x y z a c t))

#print axioms middleAmount
end Uniform2754.LightInteriorFixed
