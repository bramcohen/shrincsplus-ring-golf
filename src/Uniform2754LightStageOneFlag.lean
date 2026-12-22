import Uniform2754LightStageOneOff
import Uniform2754LightRootFlagRank

/-! UNTESTED. Stage one also vanishes where the flag read by `clip` is one. `s.state 1` reads the rank of the root at the
flag given by its `G` slot, and `rank_root_flag_one` makes that rank zero, so `state_one_flag` removes the `G = 1` entries of
stage one as `state_one_off` removes the `c`, `C` ones. No `sorry`. -/
namespace WarmCore.Intake.Light
open Token

theorem state_one_flag (s : Setup) (k i g c F C : Nat) :
    s.state 1 k i g c F 1 C = 0 := by
  show clip s.late (s.rank 0 (s.state 0)) k i g c F 1 C = 0
  unfold clip
  by_cases hk : k + i > 9
  · rw [if_pos hk]
  · rw [if_neg hk]
    unfold Flow.trim WarmCore.Intake.read
    rw [rank_root_flag_one s (k+i) g c C (by omega)]
    simp [Bits.part]

#print axioms state_one_flag
end WarmCore.Intake.Light
