import Uniform2754LightThirdLayerThreeCol0
import Uniform2754LightThirdLayerThreeCol1
import Uniform2754LightThirdLayerThreeCol2
import Uniform2754LightThirdLayerThreeCol3
import Uniform2754LightThirdLayerThreeCol4
import Uniform2754LightThirdLayerThreeCol5
import Uniform2754LightThirdLayerThreeCol6
import Uniform2754LightThirdLayerThreeCol7
import Uniform2754LightThirdLayerThreeCol8
import Uniform2754LightThirdLayerThreeCol9

namespace WarmCore.Intake.Light.Stream

/-- UNTESTED. Layer three of `thirdCell20`: all ten columns, joined by cases on the column index. -/
theorem thirdLayerThree20 (i g : Nat) (hi : i < 10) (hg : g < 10) :
    thirdCell20 3 i g = true := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact thirdLayerThreeCol0_20 g hg
  · exact thirdLayerThreeCol1_20 g hg
  · exact thirdLayerThreeCol2_20 g hg
  · exact thirdLayerThreeCol3_20 g hg
  · exact thirdLayerThreeCol4_20 g hg
  · exact thirdLayerThreeCol5_20 g hg
  · exact thirdLayerThreeCol6_20 g hg
  · exact thirdLayerThreeCol7_20 g hg
  · exact thirdLayerThreeCol8_20 g hg
  · exact thirdLayerThreeCol9_20 g hg

#print axioms thirdLayerThree20
end WarmCore.Intake.Light.Stream
