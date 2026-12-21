import Uniform2754IncompleteD1QuietSplit

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def uniformMoves (r : Row) (t : ℕ) (s : State) (i : ℕ) :=
  (List.range (if s.pending then 3 else 1)).flatMap (moves r t s i 1)

def uniformValue (p : Price) (r : Row) (t : ℕ) (f : State → ℚ) (s : State) (bit i : ℕ) :=
  ((uniformMoves r t s i).map (reward p r t f s (quietMarks s (quietSplit s bit i)))).sum

theorem uniformStep {r : Row} {t : ℕ} (early : t < r.last) (p : Price) (f : State → ℚ)
    (s source : State) (eq : source.reset r t = s)
    {bit : ℕ} (shape : s.marks.active = [] ∨ s.marks.active = List.replicate s.center bit) :
    step p r t f source = binomial s.center (uniformValue p r t f s bit) := by
  have size : s.marks.active.length ≤ s.center := by
    rcases shape with h | h <;> simp [h]
  let n := s.center - s.marks.active.length
  have e := splitBinomial s.marks.active n (uniformValue p r t f s bit)
  rw [show n + s.marks.active.length = s.center from Nat.sub_add_cancel size] at e
  rw [step_nested p r t f s source eq,←e]
  apply congrArg List.sum
  apply List.map_congr_left
  intro m hm
  rw [←listBinomial]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  have uniq := splitUnique shape hm (Nat.le_of_lt_succ (List.mem_range.mp ha))
  rw [uniformValue,←uniq,uniformMoves,sum_bind]
  simp only [afterThin,beq_eq_false_iff_ne.mpr early.ne,Bool.false_and,Bool.false_eq_true,
    if_false,quietMarks,n]

#print axioms uniformStep
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
