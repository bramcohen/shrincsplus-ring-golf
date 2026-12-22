import Uniform2754LightTail45Join
import Uniform2754LightFourthJoin0
import Uniform2754LightFifthJoin0

/-! UNTESTED. `dotCube_of_rows_split` applied to `Tail45Join` at load 20 width 16: the layer zero premises of stages four and five are discharged by
`fourthRow20` and `fifthRow20`, leaving only the layers one through nine as premises. -/
namespace Uniform2754.LightNumericBill
open WarmCore.Intake WarmCore.Intake.Light WarmCore.Intake.Light.Stream

/-- UNTESTED. The stage four dot cube from the layers one through nine alone. -/
theorem dotCube4_20_of_rest (rest : ∀ l, 1 ≤ l → l < 10 → ClippedRow smallSetup20 4 (fourthSlots smallSetup20) l) :
    dotCube smallSetup20 4 (fourthSlots smallSetup20) = true :=
  dotCube_of_rows_split smallSetup20 4 (fourthSlots smallSetup20) 1
    (fun l hl => by
      have : l = 0 := by omega
      subst this
      exact fourthRow20) rest

/-- UNTESTED. The stage five dot cube from the layers one through nine alone. -/
theorem dotCube5_20_of_rest (rest : ∀ l, 1 ≤ l → l < 10 → ClippedRow smallSetup20 5 (fifthSlots smallSetup20) l) :
    dotCube smallSetup20 5 (fifthSlots smallSetup20) = true :=
  dotCube_of_rows_split smallSetup20 5 (fifthSlots smallSetup20) 1
    (fun l hl => by
      have : l = 0 := by omega
      subst this
      exact fifthRow20) rest

/-- UNTESTED. `squareTail20_of_two_dots` with only the layers one through nine of stages four and five as premises. -/
theorem squareTail20_of_rest
    (r4 : ∀ l, 1 ≤ l → l < 10 → ClippedRow smallSetup20 4 (fourthSlots smallSetup20) l)
    (r5 : ∀ l, 1 ≤ l → l < 10 → ClippedRow smallSetup20 5 (fifthSlots smallSetup20) l) :
    squareTail smallSetup20 5 0 (smallSetup20.state 1) = true :=
  squareTail20_of_two_dots (dotCube4_20_of_rest r4) (dotCube5_20_of_rest r5)

#print axioms squareTail20_of_rest
end Uniform2754.LightNumericBill
