import Uniform2754IncompleteD1OpenBank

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

theorem dictShape {phase a : ℕ} (hp : phase < 4) (ha : a ≤ activeLimit phase) :
    ((maskDict phase a).all (fun m => m.active.length == a)) = true := by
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

theorem dictLength {phase a i : ℕ} (hp : phase < 4) (ha : a ≤ activeLimit phase)
    (hi : i < (maskDict phase a).length) : ((maskDict phase a).getD i {}).active.length = a := by
  have mem : (maskDict phase a).getD i {} ∈ maskDict phase a := by
    simp [List.getD,hi]
  exact beq_iff_eq.mp (List.all_eq_true.mp (dictShape hp ha) _ mem)

#print axioms dictLength
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
