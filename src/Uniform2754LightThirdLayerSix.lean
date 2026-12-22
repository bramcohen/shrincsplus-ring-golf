import Uniform2754LightThirdLayerSixCol0
import Uniform2754LightThirdLayerSixCol1
import Uniform2754LightThirdLayerSixCol2
import Uniform2754LightThirdLayerSixCol3
import Uniform2754LightThirdLayerSixCol4
import Uniform2754LightThirdLayerSixCol5
import Uniform2754LightThirdLayerSixCol6
import Uniform2754LightThirdLayerSixCol7
import Uniform2754LightThirdLayerSixCol8
import Uniform2754LightThirdLayerSixCol9

namespace WarmCore.Intake.Light.Stream

/-- UNTESTED. Layer 6 of `thirdCell20` for every cell inside the guard bound `6 + i + g <= 20`, joined by cases on the column. -/
theorem thirdLayerSix20 (i g : Nat) (hi : i < 10) (hg : g < 10) (hq : 6 + i + g ≤ 20) :
    thirdCell20 6 i g = true := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact thirdLayerSixCol0_20 g (by omega)
  · exact thirdLayerSixCol1_20 g (by omega)
  · exact thirdLayerSixCol2_20 g (by omega)
  · exact thirdLayerSixCol3_20 g (by omega)
  · exact thirdLayerSixCol4_20 g (by omega)
  · exact thirdLayerSixCol5_20 g (by omega)
  · exact thirdLayerSixCol6_20 g (by omega)
  · exact thirdLayerSixCol7_20 g (by omega)
  · exact thirdLayerSixCol8_20 g (by omega)
  · exact thirdLayerSixCol9_20 g (by omega)

#print axioms thirdLayerSix20
end WarmCore.Intake.Light.Stream
