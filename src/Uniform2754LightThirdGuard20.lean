import Uniform2754LightThirdLayer20
import Uniform2754LightThirdLayerOne
import Uniform2754LightThirdLayerTwo
import Uniform2754LightThirdLayerThree
import Uniform2754LightThirdLayerFour
import Uniform2754LightThirdLayerFive
import Uniform2754LightThirdLayerSix
import Uniform2754LightThirdLayerSeven
import Uniform2754LightThirdLayerEight
import Uniform2754LightThirdLayerNine

namespace WarmCore.Intake.Light.Stream

/-- UNTESTED. The third stage guard at load 20: `thirdGuard20_of_positive` with layers one to nine discharged by the layer joins
`thirdLayerOne20` to `thirdLayerNine20` (layer zero is `thirdLayer20`, used inside `thirdGuard20_of_positive`). -/
theorem thirdGuard20 : tenGuard smallSetup20 3 (thirdSlots smallSetup20) = true := by
  apply thirdGuard20_of_positive
  intro l i g hl0 hl hi hg hq
  have hq : l + i + g ≤ 20 := hq
  have h : l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 ∨ l = 8 ∨ l = 9 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact thirdLayerOne20 i g hi hg
  · exact thirdLayerTwo20 i g hi hg
  · exact thirdLayerThree20 i g hi hg
  · exact thirdLayerFour20 i g hi hg hq
  · exact thirdLayerFive20 i g hi hg hq
  · exact thirdLayerSix20 i g hi hg hq
  · exact thirdLayerSeven20 i g hi hg hq
  · exact thirdLayerEight20 i g hi hg hq
  · exact thirdLayerNine20 i g hi hg hq

#print axioms thirdGuard20
end WarmCore.Intake.Light.Stream
