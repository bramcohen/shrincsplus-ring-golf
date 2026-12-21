import Uniform2754IncompleteD1CloseReward
import Uniform2754IncompleteD1Pascal

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def closingValue (r : Row) (t : ℕ) (f : State → ℚ) (s : State) (i : ℕ) :=
  if t == r.last && i != s.center then 0 else
    ((List.range (if s.pending then 3 else 1)).map fun mode =>
      ((moves r t s i 1 mode).map (reward rankPrice r t f s s.marks)).sum).sum

theorem closeThin {r : Row} {t : ℕ} (close : closing r t = true)
    (f : State → ℚ) (s : State) {m : Marks} (mem : m ∈ splitMarks s.marks.active)
    {a : ℕ} (bound : a ≤ s.center - s.marks.active.length)
    (size : s.marks.active.length ≤ s.center) :
    afterThin rankPrice r t f s m a = closingValue r t f s (a+m.active.length) := by
  unfold afterThin closingValue
  dsimp only
  split
  · rfl
  · rename_i test
    apply congrArg List.sum
    apply List.map_congr_left
    intro mode _
    apply congrArg List.sum
    apply List.map_congr_left
    intro v hv
    exact closeReward close f s mem bound size mode hv (by simpa using test)

theorem closeStep {r : Row} {t : ℕ} (close : closing r t = true)
    (f : State → ℚ) (s source : State) (eq : source.reset r t = s)
    (size : s.marks.active.length ≤ s.center) :
    step rankPrice r t f source = binomial s.center (closingValue r t f s) := by
  rw [step_nested _ _ _ _ s source eq]
  let n := s.center - s.marks.active.length
  have e := splitBinomial s.marks.active n (closingValue r t f s)
  rw [show n+s.marks.active.length = s.center from Nat.sub_add_cancel size] at e
  rw [←e]
  apply congrArg List.sum
  apply List.map_congr_left
  intro m mem
  rw [←listBinomial]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  exact congrArg ((choose n a:ℚ) * ·)
    (closeThin close f s mem (Nat.le_of_lt_succ (List.mem_range.mp ha)) size)

#print axioms closeStep
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
