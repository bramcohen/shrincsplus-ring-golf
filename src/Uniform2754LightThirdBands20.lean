import Uniform2754LightDotCell20

namespace WarmCore.Intake.Light.Stream

theorem thirdCell20_of_bands (l i : Nat)
    (low : (List.range 5).all (thirdDot20 l i) = true)
    (high : (List.range 5).all (fun g => thirdDot20 l i (g+5)) = true)
    (g : Nat) (hg : g < 10) : thirdCell20 l i g = true := by
  rw [thirdCell20_eq_dot]
  by_cases h : g < 5
  · exact List.all_eq_true.mp low g (List.mem_range.mpr h)
  have right := List.all_eq_true.mp high (g-5) (List.mem_range.mpr (by omega))
  rwa [Nat.sub_add_cancel (by omega : 5 ≤ g)] at right

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

theorem thirdCol3_20 : ∀ g, g < 10 → thirdCell20 0 3 g = true :=
  thirdCell20_of_bands 0 3 (by decide +kernel) (by decide +kernel)

#print axioms thirdCol3_20
end WarmCore.Intake.Light.Stream
