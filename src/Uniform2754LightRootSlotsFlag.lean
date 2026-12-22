import Uniform2754LightSlotReads
import Uniform2754LightStageOneFlag

/-! UNTESTED. The slot bank of the root, `rootSlots s = s.state 1` (`rootSlots_eq`), vanishes where its `G` slot is one
(`state_one_flag`), so a lookup of a slot square row with `G = 1` can be answered without evaluating the root rank.
No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

theorem rootSlots_flag_one (s : Setup) (k i g c F C : Nat) : rootSlots s k i g c F 1 C = 0 := by
  rw [rootSlots_eq]
  exact state_one_flag s k i g c F C

#print axioms rootSlots_flag_one
end WarmCore.Intake.Light.Stream
