import Uniform2754LightThirdOrigin20
import Uniform2754LightThirdNext20
import Uniform2754LightThirdColumn20
import Uniform2754LightThirdMiddle20
import Uniform2754LightThirdUpper20
import Uniform2754LightThirdEdge20

namespace WarmCore.Intake.Light.Stream

theorem thirdLayer20 (i g : Nat) (hi : i < 10) (hg : g < 10) :
    thirdCell20 0 i g = true := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact thirdOrigin20 g hg
  · exact thirdNext20 g hg
  · exact thirdColumn20 g hg
  · exact thirdCol3_20 g hg
  · exact thirdCol4_20 g hg
  · exact thirdCol5_20 g hg
  · exact thirdCol6_20 g hg
  · exact thirdCol7_20 g hg
  · exact thirdCol8_20 g hg
  · exact thirdCol9_20 g hg

theorem thirdGuard20_of_positive
    (h : ∀ l i g, 0 < l → l < 10 → i < 10 → g < 10 → l+i+g ≤ smallSetup20.q →
      thirdCell20 l i g = true) :
    tenGuard smallSetup20 3 (thirdSlots smallSetup20) = true := by
  apply tenGuard_of_cells
  intro l i g hl hi hg hq
  cases l with
  | zero => exact thirdLayer20 i g hi hg
  | succ l => exact h _ i g (Nat.succ_pos l) hl hi hg hq

#print axioms thirdGuard20_of_positive
end WarmCore.Intake.Light.Stream
