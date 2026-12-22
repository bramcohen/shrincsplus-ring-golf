import Uniform2754LightThirdFirst20
import Uniform2754LightThirdZero

namespace WarmCore.Intake.Light.Stream

def thirdShort20 := ageCell smallSetup20 3 (thirdZero smallSetup20)

theorem thirdShort20_eq : thirdShort20 = thirdCell20 := by
  rw [thirdShort20, thirdCell20, thirdZero_eq]

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

private theorem low : (List.range 5).all (thirdShort20 0 1) = true := by
  decide +kernel

private theorem high : (List.range 5).all (fun g => thirdShort20 0 1 (g+5)) = true := by
  decide +kernel

theorem thirdNext20 (g : Nat) (hg : g < 10) : thirdCell20 0 1 g = true := by
  rw [← thirdShort20_eq]
  by_cases h : g < 5
  · exact List.all_eq_true.mp low g (List.mem_range.mpr h)
  have right := List.all_eq_true.mp high (g-5) (List.mem_range.mpr (by omega))
  rwa [Nat.sub_add_cancel (by omega : 5 ≤ g)] at right

#print axioms thirdNext20
end WarmCore.Intake.Light.Stream
