import Uniform2754IncompleteD1YoungReward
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

theorem youngList {α : Type} (l : List α) (f : α → ℚ) (g : α → ℕ) (q : ℚ)
    (h : ∀ x ∈ l, f x = q * g x) :
    (l.map f).sum = q * (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Nat.cast_add,mul_add,
      h x (by simp),ih (fun y hy => h y (by simp [hy]))]

theorem youngStepEq {r : Row} {z : ℕ × ℕ} {t k D : ℕ} {f : State → ℚ}
    {g : State → ℕ → ℕ} (hl : r.last = 7) (ht : t = 5 ∨ t = 6)
    (small : k ≤ 30) (ih : YoungValue r z (k+2) D f g) :
    YoungValue r z k (132+D) (step rankPrice r t f) (youngStep r t g) := by
  intro s flags group size hi
  have early : (t == r.last) = false := beq_eq_false_iff_ne.mpr (by omega)
  have start : r.start = 0 := by rw [Row.start,Row.block,hl]; decide
  have eq : s.reset r t = s := by rw [State.reset,if_neg (by omega)]
  rw [step_nested rankPrice r t f s s eq,youngStep]
  dsimp only
  apply youngList
  intro m hm
  have len := (splitClass hm).1.length_eq
  rw [List.length_append] at len
  apply youngList
  intro j hj
  have lt := List.mem_range.mp hj
  change j < s.center-s.marks.active.length+1 at lt
  rw [Nat.cast_mul,mul_left_comm (classDraw _ _ _ / _)]
  apply congrArg ((choose (s.center-s.marks.active.length) j : ℚ) * ·)
  simp only [afterThin,early,Bool.false_and,Bool.false_eq_true,if_false]
  have pay := youngPay (by omega : t < 8) rankPrice r f s (quietMarks s m)
    (j+m.active.length)
  rw [uniformMoves,sum_bind] at pay
  apply pay.trans
  rw [show youngMoves r t (youngBase s) (j+m.active.length) =
    youngMoves r t s (j+m.active.length) from rfl]
  apply youngList
  intro v mem
  exact youngReward hl ht small ih s flags group (quietMarks s m)
    (show m.active.length ≤ j+m.active.length by omega) (by omega) hi v mem

#print axioms youngStepEq
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
