import Uniform2754IncompleteD1ClassShift
import Uniform2754IncompleteD1MiddleCore

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def laneTerm (r : Row) (t w : ℕ) (g : State → ℕ) (s : State) (m : Marks) (v : Move) :=
  if v.weight = 0 then 0 else
  v.weight * 2^(132-v.shift) * middleRate r t s m v *
    (g (middleRoute r t s m v) <<< ((4*v.added)*w))

def laneFold (r : Row) (t w : ℕ) (g : State → ℕ) (s : State) :=
  let n := s.center-s.marks.active.length
  ((splitMarks s.marks.active).map fun m =>
    ((List.range (n+1)).map fun j =>
      choose n j * ((youngMoves r t s (j+m.active.length)).map
        (laneTerm r t w g s (quietMarks s m))).sum).sum).sum

def LaneValue (w : ℕ) (x u : State → ℕ) (g : ℕ × ℕ → State → ℕ → ℕ) :=
  ∀ s, ClassLanes w (x s) (u s) (fun z => g z s)

variable {w : ℕ} {x u : State → ℕ} {g : ℕ × ℕ → State → ℕ → ℕ}

theorem laneTermEq (ok : LaneValue w x u g) (r : Row) (t : ℕ)
    (s : State) (m : Marks) (v : Move) :
    ClassLanes w (laneTerm r t w x s m v) (laneTerm r t 0 u s m v)
      (fun z a => middleTerm r t (g z) s m a v) := by
  by_cases zero : v.weight = 0
  · simp only [laneTerm,middleTerm,zero,if_true]
    exact lanesZero w
  simp only [laneTerm,middleTerm,if_neg zero,Nat.mul_zero,Nat.shiftLeft_zero]
  have eq := lanesScale (lanesShift (ok (middleRoute r t s m v)) v.added)
    (v.weight * 2^(132-v.shift) * middleRate r t s m v)
  simpa only [mul_ite,mul_zero] using eq

#print axioms laneTermEq
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
