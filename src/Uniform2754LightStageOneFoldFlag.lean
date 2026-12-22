import Uniform2754LightStageOneFold
import Uniform2754LightStageOneFlag

/-! UNTESTED. The folded stage one age sum and the aged value vanish where the `G` slot is one: `foldAge_state_one` leaves the
single term `s.state 1 k i g 0 F G 0`, which is `0` by `state_one_flag`. No `sorry`. -/
namespace WarmCore.Intake.Light
open Token

theorem foldAge_state_one_flag (s : Setup) (a b R k i g F : Nat) :
    foldAge (s.state 1) s.q a b R k i g F 1 = 0 := by
  rw [foldAge_state_one, state_one_flag, Nat.zero_mul]

theorem aged_state_one_flag (s : Setup) (a b k i g F : Nat) :
    Flow.aged (s.state 1) s.q a b k i g F 1 = 0 := by
  rw [aged_state_one, state_one_flag, Nat.zero_mul]

#print axioms foldAge_state_one_flag
#print axioms aged_state_one_flag
end WarmCore.Intake.Light
