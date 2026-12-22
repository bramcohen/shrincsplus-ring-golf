import Uniform2754LightSecondSlots
import Uniform2754ChainWarmProofTraceStreamSupport

namespace WarmCore.Intake.Light.Stream

def shortSecond (s : Setup) : Occupancy := fun k i g c F G C =>
  if 9 < g then 0 else secondSlots s k i g c F G C

theorem shortSecond_eq (s : Setup) : shortSecond s = s.state 2 := by
  funext k i g c F G C
  unfold shortSecond
  split
  · rename_i h
    exact (support s 2 i g (by simp [gone, h]) k g c F G C (Nat.le_refl _)).symm
  · rw [secondSlots_eq]

#print axioms shortSecond_eq
end WarmCore.Intake.Light.Stream
