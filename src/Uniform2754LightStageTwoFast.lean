import Uniform2754LightStageScan
import Uniform2754LightStageOneRank

/-! UNTESTED. Stage two test from the closed rank. `state_two_fast` rewrites `s.state 2` as `clip s.late (rank1Fast s)`, so
the skipped scan of stage two can be taken directly over that occupancy: `squareSkipTwo_test` gives `s.test 2 = true` from
`squareSkipN s 2 (clip s.late (rank1Fast s)) = true`, and `scan_two` joins it with the root and stage one scans. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream
open Token

theorem squareSkipTwo_test (s : Setup) (h : squareSkipN s 2 (clip s.late (rank1Fast s)) = true) :
    s.test 2 = true :=
  squareSkipN_test s 1 (by rw [state_two_fast s]; exact h)

theorem scan_two (s : Setup) (h0 : rootClosed s = true) (h1 : squareSkip s = true)
    (h2 : squareSkipN s 2 (clip s.late (rank1Fast s)) = true) (n : Nat) (hn : n ≤ 2) : s.test n = true := by
  match n, hn with
  | 0, _ => exact rootClosed_test s h0
  | 1, _ => exact squareSkip_test s h1
  | 2, _ => exact squareSkipTwo_test s h2

#print axioms squareSkipTwo_test
#print axioms scan_two
end WarmCore.Intake.Light.Stream
