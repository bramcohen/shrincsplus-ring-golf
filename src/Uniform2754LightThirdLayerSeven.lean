import Uniform2754LightThirdLayerSevenCol0
import Uniform2754LightThirdLayerSevenCol1
import Uniform2754LightThirdLayerSevenCol2
import Uniform2754LightThirdLayerSevenCol3
import Uniform2754LightThirdLayerSevenCol4
import Uniform2754LightThirdLayerSevenCol5
import Uniform2754LightThirdLayerSevenCol6
import Uniform2754LightThirdLayerSevenCol7
import Uniform2754LightThirdLayerSevenCol8
import Uniform2754LightThirdLayerSevenCol9

namespace WarmCore.Intake.Light.Stream

/-- UNTESTED. Layer 7 of `thirdCell20` for every cell inside the guard bound `7 + i + g <= 20`, joined by cases on the column. -/
theorem thirdLayerSeven20 (i g : Nat) (hi : i < 10) (hg : g < 10) (hq : 7 + i + g ≤ 20) :
    thirdCell20 7 i g = true := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact thirdLayerSevenCol0_20 g (by omega)
  · exact thirdLayerSevenCol1_20 g (by omega)
  · exact thirdLayerSevenCol2_20 g (by omega)
  · exact thirdLayerSevenCol3_20 g (by omega)
  · exact thirdLayerSevenCol4_20 g (by omega)
  · exact thirdLayerSevenCol5_20 g (by omega)
  · exact thirdLayerSevenCol6_20 g (by omega)
  · exact thirdLayerSevenCol7_20 g (by omega)
  · exact thirdLayerSevenCol8_20 g (by omega)
  · exact thirdLayerSevenCol9_20 g (by omega)

#print axioms thirdLayerSeven20
end WarmCore.Intake.Light.Stream
