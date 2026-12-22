import Uniform2754CompleteSlotRaw
namespace Uniform2754.MarkerRaw

abbrev Rows := Fin 4 → Nat → Row
abbrev Test := Nat → Nat → Nat → Nat

def more (E : Test) (t : Term) : Test :=
  fun j l y => E (t.marks+j) (t.late+l) (t.returns+y)

def combine (W : Rows) : List (Fin 4) → Nat → Test → Nat
  | [],_,E => E 0 0 0
  | a::m,c,E => ((W a c).map fun t => t.weight * combine W m (c+t.marks) (more E t)).sum

def wanted (j e y : Nat) : Test :=
  fun j' l' y' => if j' = j ∧ l'+e = j ∧ y' = y then 1 else 0

def fixed (U : Nat) (W : Rows) (m : List (Fin 4)) (c j e y : Nat) :=
  combine W m c (wanted j e y) * U^(4-m.length)

end Uniform2754.MarkerRaw
