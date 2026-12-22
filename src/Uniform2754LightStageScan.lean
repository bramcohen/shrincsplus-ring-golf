import Uniform2754LightStageTwoGuard
import Uniform2754LightRootClosed

/-! UNTESTED. One scan statement for stages `0..m`. `scanSkip s m` is the conjunction of the skipped guard scans of stages
`1..m`. `scan_test` says `rootClosed s = true` and `scanSkip s m = true` give `s.test n = true` for every `n <= m`, joining
`rootClosed_test` (stage zero) with `squareSkipN_test` (later stages). No `sorry`. -/
namespace WarmCore.Intake.Light.Stream
open Token

def scanSkip (s : Setup) (m : Nat) : Bool :=
  (List.range m).all fun n => squareSkipN s (n+1) (s.state (n+1))

theorem scanSkip_stage (s : Setup) (m n : Nat) (h : scanSkip s m = true) (hn : n < m) :
    s.test (n+1) = true := by
  have h1 := (List.all_eq_true.mp h) n (List.mem_range.mpr hn)
  exact squareSkipN_test s n h1

theorem scan_test (s : Setup) (m : Nat) (h0 : rootClosed s = true) (h : scanSkip s m = true)
    (n : Nat) (hn : n ≤ m) : s.test n = true := by
  cases n with
  | zero => exact rootClosed_test s h0
  | succ n => exact scanSkip_stage s m n h (by omega)

#print axioms scanSkip_stage
#print axioms scan_test
end WarmCore.Intake.Light.Stream
