import Uniform2754IncompleteD1StrictMoves

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def splitBase (r : Row) (t : ℕ) (f : State → ℚ) (s : State) (m : Marks) :=
  let marks := {m with retired := m.retired ++ s.marks.retired}
  ((strictMoves r t s).map (reward rankPrice r t f s marks)).sum

theorem splitShift {s : State} {m : Marks} {j : ℕ}
    (hj : j + m.active.length < s.center) (r : Row) (t : ℕ) (f : State → ℚ) :
    afterThin rankPrice r t f s m j =
      splitBase r t (fun y => f (addState (j + m.active.length) y)) s m := by
  have h0 : 0 ≠ s.center := by omega
  simp only [afterThin,splitBase,strictMoves,bne_iff_ne.mpr hj.ne,bne_iff_ne.mpr h0]
  split
  · rfl
  rw [sum_bind]
  apply congrArg List.sum
  apply List.map_congr_left
  intro mode _
  rw [movesShift hj,List.map_map]
  rfl

theorem splitStep (r : Row) (t : ℕ) (f : State → ℚ) (s source : State)
    (eq : source.reset r t = s) :
    step rankPrice r t f source =
      ((splitMarks s.marks.active).map fun m =>
        binomial (s.center - s.marks.active.length) (afterThin rankPrice r t f s m)).sum := by
  rw [step_nested _ _ _ _ s source eq]
  apply congrArg List.sum
  apply List.map_congr_left
  intro m _
  rw [listBinomial]

#print axioms splitStep
#print axioms splitShift
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
