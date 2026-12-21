import Uniform2754IncompleteD1EarlyZero

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def rootState (k : ℕ) : State := ⟨k,k,false,0,0,{}⟩

def rootIdle (k j : ℕ) : Move :=
  ⟨j,false,0,false,if j == k then .old else .skip,4,k+2,false⟩

def firstTarget (r : Row) (k j : ℕ) :=
  target r 0 ((rootState k).reset r 0) {} (rootIdle k j)

theorem freshTotalZero {r : Row} (lo : 1 < r.width) (hi : r.width ≤ 64)
    (s : State) (f : State → ℚ) (j : ℕ) :
    (([false,true].flatMap (activate r 0 s j j 4)).map
      (reward rankPrice r 0 f s {})).sum = 0 := by
  apply List.sum_eq_zero
  intro a ha
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
  obtain ⟨b,_,mem⟩ := List.mem_flatMap.mp hv
  simp only [reward,amount,earlyActivation lo hi mem,Nat.cast_zero,zero_div,zero_mul]

theorem earlyReward {r : Row} (lo : 1 < r.width) (hi : r.width ≤ 64) (last : 0 < r.last)
    (f : State → ℚ) (k j : ℕ) :
    afterThin rankPrice r 0 f ((rootState k).reset r 0) {} j =
      if k = 0 then 0 else (1 / 2^k : ℚ) * f (firstTarget r k j) := by
  let s := (rootState k).reset r 0
  have c : s.center = k := by unfold s State.reset; split <;> rfl
  have p : s.pending = false := by unfold s State.reset; split <;> rfl
  have m : s.marks = {} := by unfold s State.reset; split <;> rfl
  have endDate := beq_eq_false_iff_ne.mpr last.ne
  change afterThin rankPrice r 0 f s {} j = _
  simp only [afterThin,m,List.nil_append,List.length_nil,endDate,Bool.false_and,
    Bool.false_eq_true,if_false,p,List.range_one,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,add_zero]
  simp only [moves,p,c,endDate,Bool.false_and,Bool.false_or,Bool.not_false,Bool.true_and,
    Bool.false_eq_true,if_false,one_mul,show (0 == (2:ℕ)) = false by decide,Bool.toNat_false,
    List.map_append,List.sum_append,freshTotalZero lo hi,add_zero]
  by_cases h : k = 0
  · simp [h]
  simp only [if_neg h,bne_iff_ne.mpr h,if_true,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,add_zero]
  change reward rankPrice r 0 f s {} (rootIdle k j) = _
  have no : closing r 0 = false := by simp [closing,last.ne]
  rw [reward,amount,multiplier]
  simp only [no,Bool.false_eq_true,if_false,mul_one]
  change (↑(4:ℕ) : ℚ) / 2^(k+2) * f (firstTarget r k j) = _
  apply congrArg (· * f (firstTarget r k j))
  rw [pow_add,div_eq_div_iff (by positivity) (by positivity)]
  norm_num
  ring

#print axioms earlyReward
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
