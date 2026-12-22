import Uniform2754LightAgeDot
import Uniform2754LightThirdFirst20
import Uniform2754LightThirdZero

namespace WarmCore.Intake.Light.Stream

def thirdDot20 := ageDot smallSetup20 3 (thirdZero smallSetup20)

theorem thirdCell20_eq_dot : thirdCell20 = thirdDot20 := by
  unfold thirdCell20 thirdDot20
  rw [thirdZero_eq]
  exact ageCell_eq_dot smallSetup20 2 (by decide) (by decide +kernel)
    (by decide +kernel) _ (thirdSlots_eq smallSetup20)

#print axioms thirdCell20_eq_dot
end WarmCore.Intake.Light.Stream
