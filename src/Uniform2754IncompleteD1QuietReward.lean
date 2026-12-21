import Uniform2754IncompleteD1QuietDates
import Uniform2754LatePrefixNested

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def quietIdle (k i : ℕ) : Move :=
  ⟨i,false,0,false,if i == k then .old else .skip,4,k+2,false⟩

def quietMarks (s : State) (m : Marks) :=
  {m with retired := m.retired ++ s.marks.retired}

theorem quietZero {r : Row} (lo : 1 < r.width) (hi : r.width ≤ 64)
    {t : ℕ} (ht : t ≤ 3) (p : Price) (s : State) (f : State → ℚ) (i : ℕ) (m : Marks) :
    (([false,true].flatMap (activate r t s i i 4)).map
      (reward p r t f s m)).sum = 0 := by
  apply List.sum_eq_zero
  intro a ha
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
  obtain ⟨b,_,mem⟩ := List.mem_flatMap.mp hv
  simp only [reward,amount,quietActivation lo hi ht mem,Nat.cast_zero,zero_div,zero_mul]

theorem quietReward {r : Row} (lo : 1 < r.width) (hi : r.width ≤ 64)
    {t : ℕ} (ht : t ≤ 3) (last : t < r.last) (p : Price) (s : State)
    (free : s.pending = false) (f : State → ℚ) (m : Marks) (a : ℕ) :
    afterThin p r t f s m a =
      if s.center = 0 then 0 else reward p r t f s (quietMarks s m)
        (quietIdle s.center (a+m.active.length)) := by
  have endDate := beq_eq_false_iff_ne.mpr last.ne
  simp only [afterThin,endDate,Bool.false_and,Bool.false_eq_true,if_false,free,List.range_one,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  simp only [moves,free,endDate,Bool.false_and,Bool.false_or,Bool.not_false,Bool.true_and,
    Bool.false_eq_true,if_false,one_mul,show (0 == (2:ℕ)) = false by decide,Bool.toNat_false,
    List.map_append,List.sum_append,quietZero lo hi ht,add_zero]
  by_cases h : s.center = 0
  · simp [h]
  simp only [if_neg h,bne_iff_ne.mpr h,if_true,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,add_zero]
  rfl

#print axioms quietReward
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
