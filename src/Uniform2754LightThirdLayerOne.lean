import Uniform2754LightThirdLayerOneStart
import Uniform2754LightThirdLayerOneCol1
import Uniform2754LightThirdLayerOneCol2
import Uniform2754LightThirdLayerOneCol3
import Uniform2754LightThirdLayerOneCol4
import Uniform2754LightThirdLayerOneCol5
import Uniform2754LightThirdLayerOneCol6
import Uniform2754LightThirdLayerOneCol7
import Uniform2754LightThirdLayerOneCol8
import Uniform2754LightThirdLayerOneCol9

namespace WarmCore.Intake.Light.Stream

/-- UNTESTED. Layer one of `thirdCell20`: all ten columns, joined by cases on the column index. -/
theorem thirdLayerOne20 (i g : Nat) (hi : i < 10) (hg : g < 10) :
    thirdCell20 1 i g = true := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact thirdLayerOneStart20 g hg
  · exact thirdLayerOneCol1_20 g hg
  · exact thirdLayerOneCol2_20 g hg
  · exact thirdLayerOneCol3_20 g hg
  · exact thirdLayerOneCol4_20 g hg
  · exact thirdLayerOneCol5_20 g hg
  · exact thirdLayerOneCol6_20 g hg
  · exact thirdLayerOneCol7_20 g hg
  · exact thirdLayerOneCol8_20 g hg
  · exact thirdLayerOneCol9_20 g hg

#print axioms thirdLayerOne20
end WarmCore.Intake.Light.Stream
