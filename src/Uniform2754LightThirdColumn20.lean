import Uniform2754LightDotCell20

namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

private theorem low : (List.range 5).all (thirdDot20 0 2) = true := by
  decide +kernel

private theorem high : (List.range 5).all (fun g => thirdDot20 0 2 (g+5)) = true := by
  decide +kernel

theorem thirdColumn20 (g : Nat) (hg : g < 10) : thirdCell20 0 2 g = true := by
  rw [thirdCell20_eq_dot]
  by_cases h : g < 5
  · exact List.all_eq_true.mp low g (List.mem_range.mpr h)
  have right := List.all_eq_true.mp high (g-5) (List.mem_range.mpr (by omega))
  rwa [Nat.sub_add_cancel (by omega : 5 ≤ g)] at right

#print axioms thirdColumn20
end WarmCore.Intake.Light.Stream
