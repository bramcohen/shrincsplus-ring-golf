import Uniform2754LightThirdLayerFiveCol0
import Uniform2754LightThirdLayerFiveCol1
import Uniform2754LightThirdLayerFiveCol2
import Uniform2754LightThirdLayerFiveCol3
import Uniform2754LightThirdLayerFiveCol4
import Uniform2754LightThirdLayerFiveCol5
import Uniform2754LightThirdLayerFiveCol6
import Uniform2754LightThirdLayerFiveCol7
import Uniform2754LightThirdLayerFiveCol8
import Uniform2754LightThirdLayerFiveCol9

namespace WarmCore.Intake.Light.Stream

/-- UNTESTED. Layer 5 of `thirdCell20` for every cell inside the guard bound `5 + i + g <= 20`, joined by cases on the column. -/
theorem thirdLayerFive20 (i g : Nat) (hi : i < 10) (hg : g < 10) (hq : 5 + i + g ≤ 20) :
    thirdCell20 5 i g = true := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact thirdLayerFiveCol0_20 g (by omega)
  · exact thirdLayerFiveCol1_20 g (by omega)
  · exact thirdLayerFiveCol2_20 g (by omega)
  · exact thirdLayerFiveCol3_20 g (by omega)
  · exact thirdLayerFiveCol4_20 g (by omega)
  · exact thirdLayerFiveCol5_20 g (by omega)
  · exact thirdLayerFiveCol6_20 g (by omega)
  · exact thirdLayerFiveCol7_20 g (by omega)
  · exact thirdLayerFiveCol8_20 g (by omega)
  · exact thirdLayerFiveCol9_20 g (by omega)

#print axioms thirdLayerFive20
end WarmCore.Intake.Light.Stream
