import Uniform2754IncompleteD1QuietSplit

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def quietValue (p : Price) (r : Row) (t : ℕ) (f : State → ℚ) (s : State) (bit i : ℕ) :=
  if s.center = 0 then 0 else reward p r t f s (quietMarks s (quietSplit s bit i))
    (quietIdle s.center i)

theorem quietStep {r : Row} (lo : 1 < r.width) (hi : r.width ≤ 64)
    {t : ℕ} (ht : t ≤ 3) (last : t < r.last) (p : Price) (f : State → ℚ)
    (s source : State) (eq : source.reset r t = s) (free : s.pending = false)
    {bit : ℕ} (shape : s.marks.active = [] ∨ s.marks.active = List.replicate s.center bit) :
    step p r t f source = binomial s.center (quietValue p r t f s bit) := by
  have size : s.marks.active.length ≤ s.center := by
    rcases shape with h | h <;> simp [h]
  let n := s.center - s.marks.active.length
  have e := splitBinomial s.marks.active n (quietValue p r t f s bit)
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
  rw [quietReward lo hi ht last p s free,quietValue,←uniq]

#print axioms quietStep
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
