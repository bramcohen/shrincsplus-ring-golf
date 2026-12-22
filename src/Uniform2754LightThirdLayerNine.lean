import Uniform2754LightThirdLayerNineCol0
import Uniform2754LightThirdLayerNineCol1
import Uniform2754LightThirdLayerNineCol2
import Uniform2754LightThirdLayerNineCol3
import Uniform2754LightThirdLayerNineCol4
import Uniform2754LightThirdLayerNineCol5
import Uniform2754LightThirdLayerNineCol6
import Uniform2754LightThirdLayerNineCol7
import Uniform2754LightThirdLayerNineCol8
import Uniform2754LightThirdLayerNineCol9

namespace WarmCore.Intake.Light.Stream

/-- UNTESTED. Layer 9 of `thirdCell20` for every cell inside the guard bound `9 + i + g <= 20`, joined by cases on the column. -/
theorem thirdLayerNine20 (i g : Nat) (hi : i < 10) (hg : g < 10) (hq : 9 + i + g ≤ 20) :
    thirdCell20 9 i g = true := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact thirdLayerNineCol0_20 g (by omega)
  · exact thirdLayerNineCol1_20 g (by omega)
  · exact thirdLayerNineCol2_20 g (by omega)
  · exact thirdLayerNineCol3_20 g (by omega)
  · exact thirdLayerNineCol4_20 g (by omega)
  · exact thirdLayerNineCol5_20 g (by omega)
  · exact thirdLayerNineCol6_20 g (by omega)
  · exact thirdLayerNineCol7_20 g (by omega)
  · exact thirdLayerNineCol8_20 g (by omega)
  · exact thirdLayerNineCol9_20 g (by omega)

#print axioms thirdLayerNine20
end WarmCore.Intake.Light.Stream
