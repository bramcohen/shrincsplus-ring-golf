import Uniform2754LightThirdSlots
import Uniform2754LightSecondCube20
import Uniform2754LightSquareHigh20
import Uniform2754LightLastCubes

namespace Uniform2754.LightNumericBill
open WarmCore.Intake WarmCore.Intake.Light WarmCore.Intake.Light.Stream

theorem squareTail20_of_last_three
    (last : lateCubes smallSetup20 2 0 (thirdSlots smallSetup20) = true) :
    squareTail smallSetup20 5 0 (smallSetup20.state 1) = true := by
  apply tail_of_first_cube
  · rw [← slotSquare_eq]
    exact slots20
  · rw [cubeRun, Bool.and_eq_true, clip_tailPrice]
    rw [thirdSlots_eq] at last
    exact ⟨secondCube20, cubeRun_of_late smallSetup20 2 0 last⟩

#print axioms squareTail20_of_last_three
end Uniform2754.LightNumericBill
