import Uniform2754LatePrefixFold
import Uniform2754LatePrefixSlots
import Mathlib.Data.Nat.Basic
import Uniform2754LatePrefixNested
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

theorem quietPoint {u t dist : ℕ} (hu : 1 < u) (hi : u ≤ 64)
    (ht : t ≤ 4) (hd : 1024 ≤ dist) (fresh : Bool) : point u t dist fresh = 0 := by
  have lo : 0 < (u-1)*2^t := Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
  have h : ¬ dist < u*2^t := by
    have e := Nat.mul_le_mul hi (Nat.pow_le_pow_right (by decide : 0 < 2) ht)
    omega
  have e : (u-1)*2^t-1 < (u-1)*2^t := Nat.sub_lt lo (by decide)
  simp [point,h,show t < 9 by omega,ceilDiv,Nat.div_eq_of_lt e]

theorem quietTotal {r : Row} (lo : 1 < r.width) (hi : r.width ≤ 64) (s : State)
    (a : Bool) (date : ℕ) {t dist : ℕ} (ht : t ≤ 4) (hd : 1024 ≤ dist) (size : ℕ) :
    s.total r date a t dist size = 0 := by
  simp [State.total,quietPoint lo hi ht hd]

theorem quietActivation {r : Row} (lo : 1 < r.width) (hi : r.width ≤ 64)
    {t : ℕ} (ht : t ≤ 3) {s : State} {i next w : ℕ} {a : Bool} {v : Move}
    (hv : v ∈ activate r t s i next w a) : v.weight = 0 := by
  unfold activate at hv
  simp only [quietTotal lo hi s a t (show t ≤ 4 by omega) (show 1024 ≤ 1024 by decide),
    quietTotal lo hi s a t (show t ≤ 4 by omega) (show 1024 ≤ 2049 by decide),
    quietTotal lo hi s a t (show t+1 ≤ 4 by omega) (show 1024 ≤ 1024 by decide),
    Nat.add_zero,Nat.mul_zero,Nat.zero_mul] at hv
  by_cases empty : s.slots r a = 0
  · rw [if_pos empty] at hv
    contradiction
  rw [if_neg empty,List.mem_append] at hv
  generalize (if t < r.start then t else t-r.start) = age at hv
  rcases hv with direct | pair
  · split at direct
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at direct
      rcases direct with rfl|rfl|rfl <;> rfl
    contradiction
  split at pair
  · obtain ⟨c,_,hc⟩ := List.mem_flatMap.mp pair
    split at hc
    · rw [List.mem_singleton] at hc
      subst v
      rfl
    contradiction
  contradiction

end LoadFamily
end Prefix
end
noncomputable section
open Finset
open scoped Classical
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

end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
