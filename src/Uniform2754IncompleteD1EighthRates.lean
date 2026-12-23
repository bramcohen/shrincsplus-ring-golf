import Uniform2754IncompleteD1EighthFast

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def eighthQuote (r : Row) (s : State) (m : Marks) : Check → ℕ
  | .skip => maskRate 7 7 (7 == r.last) s.center .skip m
  | .old => maskRate 7 7 (7 == r.last) s.center .old m
  | .join => maskRate 7 7 (7 == r.last) s.center .join m
  | .leave => maskRate 7 7 (7 == r.last) s.center .leave m

def eighthTerm (r : Row) (w : ℕ) (s : State) (m : Marks) (v : Move) :=
  if v.weight = 0 then 0 else
  v.weight * 2^(132-v.shift) * eighthQuote r s m v.check *
    (fastLast r w (middleRoute r 7 s m v) <<< ((4*v.added)*w))

def eighthRow (r : Row) (w : ℕ) (s : State) :=
  let n := s.center-s.marks.active.length
  ((splitMarks s.marks.active).map fun m =>
    ((List.range (n+1)).map fun j =>
      choose n j * ((youngMoves r 7 s (j+m.active.length)).map
        (eighthTerm r w s (quietMarks s m))).sum).sum).sum

theorem eighthQuoteEq (r : Row) (s : State) (m : Marks) (v : Move) :
    eighthQuote r s m v.check = middleRate r 7 s m v := by
  rw [middleRate,if_pos (by simp [closing]),moveRate]
  cases v.check <;> rfl

theorem eighthRowEq (r : Row) : eighthRow r = laneSeven r := by
  rw [←fastLastFoldEq]
  have eq (w : ℕ) (s : State) (m : Marks) :
      eighthTerm r w s m = laneTerm r 7 w (fastLast r w) s m := by
    funext v
    rw [eighthTerm,laneTerm,eighthQuoteEq]
  funext w s
  simp only [eighthRow,eq,fastLastFold,laneFold]

#print axioms eighthRowEq
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
