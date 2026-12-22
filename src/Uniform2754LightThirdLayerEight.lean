import Uniform2754LightThirdLayerEightCol0
import Uniform2754LightThirdLayerEightCol1
import Uniform2754LightThirdLayerEightCol2
import Uniform2754LightThirdLayerEightCol3
import Uniform2754LightThirdLayerEightCol4
import Uniform2754LightThirdLayerEightCol5
import Uniform2754LightThirdLayerEightCol6
import Uniform2754LightThirdLayerEightCol7
import Uniform2754LightThirdLayerEightCol8
import Uniform2754LightThirdLayerEightCol9

namespace WarmCore.Intake.Light.Stream

/-- UNTESTED. Layer 8 of `thirdCell20` for every cell inside the guard bound `8 + i + g <= 20`, joined by cases on the column. -/
theorem thirdLayerEight20 (i g : Nat) (hi : i < 10) (hg : g < 10) (hq : 8 + i + g ≤ 20) :
    thirdCell20 8 i g = true := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact thirdLayerEightCol0_20 g (by omega)
  · exact thirdLayerEightCol1_20 g (by omega)
  · exact thirdLayerEightCol2_20 g (by omega)
  · exact thirdLayerEightCol3_20 g (by omega)
  · exact thirdLayerEightCol4_20 g (by omega)
  · exact thirdLayerEightCol5_20 g (by omega)
  · exact thirdLayerEightCol6_20 g (by omega)
  · exact thirdLayerEightCol7_20 g (by omega)
  · exact thirdLayerEightCol8_20 g (by omega)
  · exact thirdLayerEightCol9_20 g (by omega)

#print axioms thirdLayerEight20
end WarmCore.Intake.Light.Stream
