import Uniform2754LightLateRank

/-! UNTESTED. The late states are iterates of one map. For `4 <= n`, `s.state (n+1)` is the clip of the shared late rank
applied to `s.state n` (`state_late_succ`), so `state_five` (from stage four) and `state_six` (from stage five) are the same
formula with different inputs. No `sorry`. -/
namespace WarmCore.Intake.Light

theorem state_late_succ (s : Setup) (n : Nat) (h : 4 ≤ n) :
    s.state (n+1) = clip s.late (rows s.q 1 1 (s.state n) (pairs s.middle)) := by
  show clip s.late (s.rank n (s.state n)) = _
  rw [rank_late s n h]

theorem state_five (s : Setup) :
    s.state 5 = clip s.late (rows s.q 1 1 (s.state 4) (pairs s.middle)) :=
  state_late_succ s 4 (by omega)

theorem state_six (s : Setup) :
    s.state 6 = clip s.late (rows s.q 1 1 (s.state 5) (pairs s.middle)) :=
  state_late_succ s 5 (by omega)

#print axioms state_late_succ
#print axioms state_six
end WarmCore.Intake.Light
