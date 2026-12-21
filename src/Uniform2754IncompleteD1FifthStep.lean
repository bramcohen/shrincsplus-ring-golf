import Uniform2754IncompleteD1FifthReward
import Uniform2754IncompleteD1Pascal

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def fifthIdle (p : Price) (r : Row) (f : State → ℚ) (s : State) (i : ℕ) :=
  if s.center = 0 then 0 else reward p r 4 f s {} (quietIdle s.center i)

def fifthExtra (p : Price) (r : Row) (f : State → ℚ) (s : State) :=
  if 1 < s.slots r true then reward p r 4 f s {} (fifthPair r s s.center) else 0

theorem fifthStep {r : Row} (lo : 1 < r.width) (hi : r.width ≤ 64)
    (last : 4 < r.last) (p : Price) (s source : State) (eq : source.reset r 4 = s)
    (free : s.pending = false) (empty : s.marks = {}) (f : State → ℚ) :
    step p r 4 f source = binomial s.center (fifthIdle p r f s) + fifthExtra p r f s := by
  rw [step_nested p r 4 f s source eq]
  simp only [empty,List.length_nil,Nat.sub_zero,splitMarks,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,add_zero,listBinomial]
  have each (i : ℕ) :
      afterThin p r 4 f s {} i =
        fifthIdle p r f s i + if i = s.center then fifthExtra p r f s else 0 := by
    rw [fifthReward lo hi last p s free]
    by_cases h : i = s.center
    · simp [quietMarks,empty,h,fifthIdle,fifthExtra]
    simp [quietMarks,empty,h,fifthIdle]
  rw [funext each,binomial_add]
  congr 1
  simp [binomial,mem_range]

#print axioms fifthStep
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
