import Uniform2754IncompleteD1FifthPair

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

theorem fifthReward {r : Row} (lo : 1 < r.width) (hi : r.width ≤ 64)
    (last : 4 < r.last) (p : Price) (s : State) (free : s.pending = false)
    (f : State → ℚ) (m : Marks) (a : ℕ) :
    afterThin p r 4 f s m a =
      (if s.center = 0 then 0 else reward p r 4 f s (quietMarks s m)
        (quietIdle s.center (a+m.active.length))) +
      (if a+m.active.length = s.center ∧ 1 < s.slots r true then
        reward p r 4 f s (quietMarks s m) (fifthPair r s (a+m.active.length)) else 0) := by
  have endDate := beq_eq_false_iff_ne.mpr last.ne
  simp only [afterThin,endDate,Bool.false_and,Bool.false_eq_true,if_false,free,List.range_one,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  simp only [moves,free,endDate,Bool.false_and,Bool.false_or,Bool.not_false,Bool.true_and,
    Bool.false_eq_true,if_false,one_mul,show (0 == (2:ℕ)) = false by decide,Bool.toNat_false,
    List.map_append,List.sum_append,fifthActivation lo hi,add_zero]
  apply congrArg (· + _)
  by_cases h : s.center = 0
  · simp [h]
  simp only [if_neg h,bne_iff_ne.mpr h,if_true,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,add_zero]
  rfl

#print axioms fifthReward
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
