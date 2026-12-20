import Uniform2754ChainWarmProofTraceLight
import Mathlib.Tactic.SplitIfs

/-!
UNTESTED draft (not built by the author).

`clip` and `eligible` of the stream machine only remove mass: pointwise,
`clip late R <= read R` (the freshly read occupancy) and `eligible W <= W`.
-/

namespace WarmCore.Intake.Light

theorem clip_le (late : Nat) (R : Bank) (k i g c F G C : Nat) :
    clip late R k i g c F G C ≤ WarmCore.Intake.read R k i g c F G C := by
  unfold clip WarmCore.Intake.Flow.trim
  dsimp only
  split_ifs <;> omega

#print axioms clip_le

theorem eligible_le (W : Occupancy) (k i g c F G C : Nat) :
    eligible W k i g c F G C ≤ W k i g c F G C := by
  unfold eligible
  split_ifs <;> omega

#print axioms eligible_le

theorem clip_zero_of_late (late : Nat) (R : Bank) (k i g c F G C : Nat)
    (h : WarmCore.Intake.read R k i g c F G C < late) :
    clip late R k i g c F G C = 0 := by
  unfold clip WarmCore.Intake.Flow.trim
  dsimp only
  split_ifs <;> first | rfl | omega

#print axioms clip_zero_of_late

end WarmCore.Intake.Light
