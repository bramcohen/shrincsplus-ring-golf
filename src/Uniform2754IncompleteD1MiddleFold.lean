import Uniform2754IncompleteD1MiddleReward
import Uniform2754IncompleteD1YoungStep
import Uniform2754IncompleteD1SplitClass

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

theorem middleFoldEq {r : Row} {b t k D : ℕ} {f : State → ℚ}
    {g : State → ℕ → ℕ} (ht : t < 8) (ne : t ≠ r.last) (nt : t ≠ r.start)
    (small : k ≤ 34) (ih : MiddleValue r b (k+2) D f g) :
    MiddleValue r b k (180+D) (step rankPrice r t f) (middleFold r t g) := by
  intro s size hi
  have early := beq_eq_false_iff_ne.mpr ne
  have eq : s.reset r t = s := by rw [State.reset,if_neg nt]
  rw [step_nested rankPrice r t f s s eq,middleFold]
  dsimp only
  apply youngList
  intro m hm
  have len := (splitClass hm).1.length_eq
  rw [List.length_append] at len
  apply youngList
  intro j hj
  have lt := List.mem_range.mp hj
  change j < s.center-s.marks.active.length+1 at lt
  rw [Nat.cast_mul,mul_left_comm (drawFactor _ _ _ / _)]
  apply congrArg ((choose (s.center-s.marks.active.length) j : ℚ) * ·)
  simp only [afterThin,early,Bool.false_and,Bool.false_eq_true,if_false]
  have pay := youngPay ht rankPrice r f s (quietMarks s m)
    (j+m.active.length)
  rw [uniformMoves,sum_bind] at pay
  apply pay.trans
  rw [show youngMoves r t (youngBase s) (j+m.active.length) =
    youngMoves r t s (j+m.active.length) from rfl]
  apply youngList
  intro v mem
  exact middleMove ne small ih s (quietMarks s m)
    (show m.active.length ≤ j+m.active.length by omega) (by omega) hi v mem

#print axioms middleFoldEq
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
