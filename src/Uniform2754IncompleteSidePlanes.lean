import Uniform2754IncompleteSideWide

namespace Uniform2754.SideEval.Wide

/-- Expand bit i of each rate to a mask of the low k bits of its digit. -/
def plane (w n k rates i : Nat) :=
  ((rates >>> i) &&& ones w n) * ((1 <<< k)-1)

def piece (w n k rates v i : Nat) :=
  Nat.shiftLeft (Nat.land v (plane w n k rates i)) i

/-- Skip the low bits when the prices are known to be divisible by 2^lo. -/
def product (w n k rates v lo : Nat) : Nat → Nat
  | 0 => 0
  | len+1 => Nat.add (product w n k rates v lo len) (piece w n k rates v (lo+len))

def roundUp (w n k shift z : Nat) :=
  Nat.land (Nat.shiftRight (Nat.add z (ones w n * ((1 <<< shift)-1))) shift)
    (ones w n * ((1 <<< k)-1))

#print axioms product
end Uniform2754.SideEval.Wide
