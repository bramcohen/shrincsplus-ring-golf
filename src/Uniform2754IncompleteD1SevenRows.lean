import Uniform2754IncompleteD1SevenCache
import Uniform2754IncompleteD1SevenBook

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false
set_option exponentiation.threshold 512

def sevenEntry (data : ℕ) : SevenBook := fun j m a =>
  (data >>> ((15*j+5*m+a)*448)) % 2^448

def sevenRowOK (r : Row) (cache data j : ℕ) :=
  (List.range 5).all fun a =>
    (sevenEntry data j 0 a == fastSeven r cache (quietState 0 j 0 []) a) &&
    (if j ≤ 3 then sevenEntry data j 1 a == fastSeven r cache (quietState 0 j 1 []) a
       else true) &&
    (sevenEntry data j 2 a == fastSeven r cache ⟨j,0,true,8,7,{}⟩ a)

theorem sevenRows {r : Row} {cache data : ℕ} (ok : sixReady r cache)
    (rows : ∀ j ≤ r.lanes, sevenRowOK r cache data j = true) :
    SevenReady r (sevenEntry data) := by
  simp only [sevenRowOK,List.all_eq_true,List.mem_range,Bool.and_eq_true,
    fastSevenEq ok,beq_iff_eq] at rows
  constructor
  · intro j hj a ha
    exact (rows j hj a (by omega)).1.1
  · intro j hj small a ha
    have h := (rows j hj a (by omega)).1.2
    simpa only [if_pos small,beq_iff_eq] using h
  intro j hj a ha
  exact (rows j hj a (by omega)).2

#print axioms sevenRows
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
