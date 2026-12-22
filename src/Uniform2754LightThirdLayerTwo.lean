import Uniform2754LightThirdLayerTwoCol0
import Uniform2754LightThirdLayerTwoCol1
import Uniform2754LightThirdLayerTwoCol2
import Uniform2754LightThirdLayerTwoCol3
import Uniform2754LightThirdLayerTwoCol4
import Uniform2754LightThirdLayerTwoCol5
import Uniform2754LightThirdLayerTwoCol6
import Uniform2754LightThirdLayerTwoCol7
import Uniform2754LightThirdLayerTwoCol8
import Uniform2754LightThirdLayerTwoCol9

namespace WarmCore.Intake.Light.Stream

/-- UNTESTED. Layer two of `thirdCell20`: all ten columns, joined by cases on the column index. -/
theorem thirdLayerTwo20 (i g : Nat) (hi : i < 10) (hg : g < 10) :
    thirdCell20 2 i g = true := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact thirdLayerTwoCol0_20 g hg
  · exact thirdLayerTwoCol1_20 g hg
  · exact thirdLayerTwoCol2_20 g hg
  · exact thirdLayerTwoCol3_20 g hg
  · exact thirdLayerTwoCol4_20 g hg
  · exact thirdLayerTwoCol5_20 g hg
  · exact thirdLayerTwoCol6_20 g hg
  · exact thirdLayerTwoCol7_20 g hg
  · exact thirdLayerTwoCol8_20 g hg
  · exact thirdLayerTwoCol9_20 g hg

#print axioms thirdLayerTwo20
end WarmCore.Intake.Light.Stream
