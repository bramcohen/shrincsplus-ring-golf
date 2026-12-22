import Uniform2754LightThirdLayerFourCol0
import Uniform2754LightThirdLayerFourCol1
import Uniform2754LightThirdLayerFourCol2
import Uniform2754LightThirdLayerFourCol3
import Uniform2754LightThirdLayerFourCol4
import Uniform2754LightThirdLayerFourCol5
import Uniform2754LightThirdLayerFourCol6
import Uniform2754LightThirdLayerFourCol7
import Uniform2754LightThirdLayerFourCol8
import Uniform2754LightThirdLayerFourCol9

namespace WarmCore.Intake.Light.Stream

/-- UNTESTED. Layer 4 of `thirdCell20` for every cell inside the guard bound `4 + i + g <= 20`, joined by cases on the column. -/
theorem thirdLayerFour20 (i g : Nat) (hi : i < 10) (hg : g < 10) (hq : 4 + i + g ≤ 20) :
    thirdCell20 4 i g = true := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact thirdLayerFourCol0_20 g (by omega)
  · exact thirdLayerFourCol1_20 g (by omega)
  · exact thirdLayerFourCol2_20 g (by omega)
  · exact thirdLayerFourCol3_20 g (by omega)
  · exact thirdLayerFourCol4_20 g (by omega)
  · exact thirdLayerFourCol5_20 g (by omega)
  · exact thirdLayerFourCol6_20 g (by omega)
  · exact thirdLayerFourCol7_20 g (by omega)
  · exact thirdLayerFourCol8_20 g (by omega)
  · exact thirdLayerFourCol9_20 g (by omega)

#print axioms thirdLayerFour20
end WarmCore.Intake.Light.Stream
