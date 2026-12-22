import Uniform2754LightLateDots

namespace Uniform2754.LightNumericBill
open WarmCore.Intake WarmCore.Intake.Light WarmCore.Intake.Light.Stream

def dotTail (s : Setup) : Nat → Nat → Occupancy → Bool
  | 0, n, W => dotCube s (n+3) W
  | f+1, n, W =>
    dotCube s (n+3) W &&
      dotTail s f (n+1) (clip s.late (tenRank s (n+3) W))

theorem lateCubes_eq_dotTail (s : Setup) (hu : s.u ≤ 64) (hq : s.q ≤ 28)
    (f n : Nat) :
    lateCubes s f n (s.state (n+3)) = dotTail s f n (s.state (n+3)) := by
  induction f generalizing n with
  | zero =>
    exact tenGuard_eq_dotCube s hu hq (n+2) (by omega)
  | succ f ih =>
    rw [lateCubes, dotTail, tenGuard_eq_dotCube s hu hq (n+2) (by omega),
      tenRank_eq s (n+2) (by omega), clip_tailPrice]
    exact congrArg (fun b => dotCube s (n+3) (s.state (n+3)) && b) (ih (n+1))

#print axioms lateCubes_eq_dotTail
end Uniform2754.LightNumericBill
