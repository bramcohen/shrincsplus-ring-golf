import Uniform2754IncompleteD1MaskRate
import Uniform2754IncompleteD1CloseStep
import Uniform2754IncompleteD1RankOracle

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def moveRate (r : Row) (t : ℕ) (s : State) (v : Move) (m : Marks) :=
  maskRate (priceDate t) t (t == r.last) s.center v.check m

theorem moveRateEq (r : Row) (t : ℕ) (s : State) (v : Move) (m : Marks) :
    moveRate r t s v m =
      let x := updated t (masked s m) m v
      rankPrice t (t == r.last) (x.active ++ x.retired) := by
  rw [moveRate,maskRateEq,←rankOracleEq]
  rfl

theorem closeMasked {r : Row} {t : ℕ} (cl : closing r t = true)
    (f : State → ℚ) (s : State) (m : Marks) (v : Move) :
    reward rankPrice r t f (masked s m) m v =
      (moveRate r t s v m : ℚ) *
        ((v.weight : ℚ) / 2^v.shift / unit * f (target r t s {} v)) := by
  have dest : target r t (masked s m) m v = target r t s {} v := by
    simp only [target,cl,if_true]
    rfl
  rw [reward,dest,amount,multiplier,moveRateEq]
  simp only [cl,if_true]
  ring

theorem closeUniform {r : Row} {t : ℕ} (cl : closing r t = true)
    (f : State → ℚ) (s : State) (m : Marks) (j : ℕ) :
    closingValue r t f (masked s m) j =
      if t == r.last && j != s.center then 0 else
      ((uniformMoves r t s j).map fun v =>
        (moveRate r t s v m : ℚ) *
          ((v.weight : ℚ) / 2^v.shift / unit * f (target r t s {} v))).sum := by
  simp only [closingValue,show (masked s m).center = s.center from rfl,
    show (masked s m).pending = s.pending from rfl,show (masked s m).marks = m from rfl,
    maskedMoves,uniformMoves,sum_bind]
  split
  · rfl
  apply congrArg List.sum
  apply List.map_congr_left
  intro mode _
  apply congrArg List.sum
  apply List.map_congr_left
  intro v _
  exact closeMasked cl _ _ _ _

#print axioms closeUniform
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
