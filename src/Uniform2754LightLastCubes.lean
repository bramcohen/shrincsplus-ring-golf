import Uniform2754LightCubeRun
import Uniform2754LightAgeGuard

namespace Uniform2754.LightNumericBill
open WarmCore.Intake WarmCore.Intake.Light WarmCore.Intake.Light.Stream

def lateCubes (s : Setup) : Nat → Nat → Occupancy → Bool
  | 0, n, W => tenGuard s (n+3) W
  | f+1, n, W =>
    tenGuard s (n+3) W &&
      lateCubes s f (n+1) (clip s.late (tenRank s (n+3) W))

theorem cubeRun_of_late (s : Setup) (f n : Nat)
    (h : lateCubes s f n (s.state (n+3)) = true) :
    cubeRun s f (n+1) (s.state (n+3)) = true := by
  induction f generalizing n with
  | zero =>
    rw [lateCubes] at h
    exact cubeGuard_of_ten s (n+2) (by omega) h
  | succ f ih =>
    rw [lateCubes, tenRank_eq s (n+2) (by omega), clip_tailPrice, Bool.and_eq_true] at h
    rw [cubeRun, Bool.and_eq_true]
    refine ⟨cubeGuard_of_ten s (n+2) (by omega) h.1, ?_⟩
    rw [clip_tailPrice]
    exact ih (n+1) h.2

#print axioms cubeRun_of_late
end Uniform2754.LightNumericBill
