import Uniform2754IncompleteD1RouteShape

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 80000000

theorem dictCap {phase a : ℕ} (hp : phase < 4) (ha : a ≤ activeLimit phase) :
    0 < (maskDict phase a).length ∧ (maskDict phase a).length ≤ 89 := by
  interval_cases phase
  · change a ≤ 0 at ha
    interval_cases a
    decide +kernel
  · change a ≤ 3 at ha
    interval_cases a <;> decide +kernel
  · change a ≤ 4 at ha
    interval_cases a <;> decide +kernel
  · change a ≤ 5 at ha
    interval_cases a <;> decide +kernel

theorem rateCapacity {n b w : ℕ} (hn : n ≤ 89) (hw : b + 65 ≤ w) :
    n*n*(2^b * 2^52) < 2^w := by
  calc
    _ = 2^b * (n*n*2^52) := by ac_rfl
    _ < 2^b * 2^65 := by
      apply Nat.mul_lt_mul_of_pos_left _ (Nat.pow_pos (by decide))
      have le := Nat.mul_le_mul hn hn
      omega
    _ = 2^(b+65) := (Nat.pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hw

#print axioms dictCap
#print axioms rateCapacity
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
