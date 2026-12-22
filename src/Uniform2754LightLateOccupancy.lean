import Uniform2754LightFifthSlots

namespace Uniform2754.LightNumericBill
open WarmCore.Intake WarmCore.Intake.Light WarmCore.Intake.Light.Stream

/-- UNTESTED. The occupancy at stages three, four and five: `thirdZero`, `fourthSlots` and `fifthSlots`. -/
def lateOccupancy (s : Setup) : Nat → Occupancy
  | 4 => fourthSlots s
  | 5 => fifthSlots s
  | _ => thirdZero s

/-- UNTESTED. On stages three to five `lateOccupancy` is the stage state, by `thirdZero_eq`, `thirdSlots_eq`, `fourthSlots_eq` and `fifthSlots_eq`. -/
theorem lateOccupancy_eq (s : Setup) (j : Nat) (h3 : 3 ≤ j) (h5 : j ≤ 5) : lateOccupancy s j = s.state j := by
  have h : j = 3 ∨ j = 4 ∨ j = 5 := by omega
  rcases h with rfl | rfl | rfl
  · show thirdZero s = s.state 3
    rw [thirdZero_eq, thirdSlots_eq]
  · exact fourthSlots_eq s
  · exact fifthSlots_eq s

#print axioms lateOccupancy_eq
end Uniform2754.LightNumericBill
