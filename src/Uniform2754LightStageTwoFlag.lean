import Uniform2754LightStageOneRank
import Uniform2754LightSkipDotFlag
import Uniform2754ChainWarmProofTraceStreamSupport

/-! UNTESTED. Stage two vanishes where its last slot is one. `rank1Fast` is the fee of `skipDot`, and `skipDot_flag_one` makes
the dot zero at `G = 1`, so `rank1Fast s l i g F 1 = 0` for `l < 10` (`Stream.feeZero`). `s.state 2` is `clip` of that rank
and `clip` reads the rank with its own `C` slot as the last place, so `state_two_flag` gives `s.state 2 k i g c F G 1 = 0`.
No `sorry`. -/
namespace WarmCore.Intake.Light.Stream
open Token

theorem rank1Fast_flag_one (s : Setup) (l i g F : Nat) (e : l < 10) : rank1Fast s l i g F 1 = 0 := by
  unfold rank1Fast
  rw [skipDot_flag_one, Stream.feeZero l e]

end WarmCore.Intake.Light.Stream

namespace WarmCore.Intake.Light
open Token

theorem state_two_flag (s : Setup) (k i g c F G : Nat) : s.state 2 k i g c F G 1 = 0 := by
  rw [Stream.state_two_fast]
  unfold clip
  by_cases hk : k + i > 9
  · rw [if_pos hk]
  · rw [if_neg hk]
    unfold Flow.trim WarmCore.Intake.read
    rw [Stream.rank1Fast_flag_one s (k+i) g c G (by omega)]
    simp [Bits.part]

#print axioms Stream.rank1Fast_flag_one
#print axioms state_two_flag
end WarmCore.Intake.Light
