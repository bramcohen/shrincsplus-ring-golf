import Uniform2754LightGuardClip
import Uniform2754LightTraceSweep

/-! UNTESTED. Only the initial test needs the full occupancy domain. -/
namespace Uniform2754.LightNumericBill
open WarmCore.Intake WarmCore.Intake.Light WarmCore.Intake.Light.Stream

def squareTail (s : Setup) : Nat → Nat → Occupancy → Bool
  | 0, _, _ => true
  | f+1, n, W =>
    squareGuard s (n+1) W &&
      squareTail s f (n+1) (clip s.late (s.rank (n+1) W))

theorem sweep_of_squareTail (s : Setup) (f n : Nat)
    (h : squareTail s f n (s.state (n+1)) = true) :
    sweepAux s f (n+1) (s.state (n+1)) = true := by
  induction f generalizing n with
  | zero => rfl
  | succ f ih =>
    rw [squareTail, Bool.and_eq_true] at h
    rw [sweepAux, Bool.and_eq_true]
    exact ⟨squareGuard_next s n h.1, ih (n+1) h.2⟩

theorem sweep_of_root_tail (s : Setup) (first : s.test 0 = true)
    (tail : squareTail s 5 0 (s.state 1) = true) :
    sweepAux s 6 0 (s.state 0) = true := by
  rw [sweepAux, Bool.and_eq_true]
  exact ⟨first, sweep_of_squareTail s 5 0 tail⟩

#print axioms sweep_of_root_tail
end Uniform2754.LightNumericBill
