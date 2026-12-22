import Uniform2754LightTailRank
import Uniform2754LightClipSweep
import Uniform2754LightGuardCube

/-! UNTESTED. Carry the sparse rank only when a subsequent guard needs it. -/
namespace Uniform2754.LightNumericBill
open WarmCore.Intake WarmCore.Intake.Light WarmCore.Intake.Light.Stream

def cubeRun (s : Setup) : Nat → Nat → Occupancy → Bool
  | 0, n, W => cubeGuard s (n+2) W
  | f+1, n, W =>
    cubeGuard s (n+2) W &&
      cubeRun s f (n+1) (clip s.late (tailPrice s (n+2) W))

theorem squareTail_of_cubeRun (s : Setup) (f n : Nat)
    (h : cubeRun s f n (s.state (n+2)) = true) :
    squareTail s (f+1) (n+1) (s.state (n+2)) = true := by
  induction f generalizing n with
  | zero =>
    rw [cubeRun] at h
    rw [squareTail, Bool.and_eq_true]
    exact ⟨square_of_cube s (n+2) (by omega) h, rfl⟩
  | succ f ih =>
    rw [cubeRun, clip_tailPrice, Bool.and_eq_true] at h
    rw [squareTail, Bool.and_eq_true]
    exact ⟨square_of_cube s (n+2) (by omega) h.1, ih (n+1) h.2⟩

theorem tail_of_first_cube (s : Setup)
    (first : squareGuard s 1 (s.state 1) = true)
    (rest : cubeRun s 3 0 (s.state 2) = true) :
    squareTail s 5 0 (s.state 1) = true := by
  rw [squareTail, Bool.and_eq_true]
  exact ⟨first, squareTail_of_cubeRun s 3 0 rest⟩

#print axioms tail_of_first_cube
end Uniform2754.LightNumericBill
