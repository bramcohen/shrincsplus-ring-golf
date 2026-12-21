import Uniform2754IncompleteD1QuietReward

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def fifthPair (r : Row) (s : State) (i : ℕ) : Move :=
  let n := s.slots r true
  ⟨i,true,2,s.pending,.skip,
    4 * s.total r 4 true 5 1024 n * s.total r 4 true 5 1023 (n-1),
    s.center+2+96,true⟩

theorem fifthActivation {r : Row} (lo : 1 < r.width) (hi : r.width ≤ 64)
    (p : Price) (s : State) (f : State → ℚ) (i : ℕ) (m : Marks) :
    (([false,true].flatMap (activate r 4 s i i 4)).map
      (reward p r 4 f s m)).sum =
    if i = s.center ∧ 1 < s.slots r true then reward p r 4 f s m (fifthPair r s i) else 0 := by
  have age : (if 4 < r.start then 4 else 4-r.start) < 8 := by split <;> omega
  have old : activate r 4 s i i 4 false = [] := by
    simp [activate,show ¬ (if 4 < r.start then 4 else 4-r.start) ≥ 9 by omega,
      show ¬ (if 4 < r.start then 4 else 4-r.start) ≥ 8 by omega]
  have zero (v : Move) (h : v.weight = 0) : reward p r 4 f s m v = 0 := by
    simp [reward,amount,h]
  simp only [List.flatMap_cons,List.flatMap_nil,old,List.nil_append,List.append_nil]
  by_cases empty : s.slots r true = 0
  · simp [activate,empty]
  simp only [activate,if_neg empty,Bool.true_or,if_true,List.map_append,List.sum_append]
  have dead : ∀ c, s.total r 4 true 4 1024 c = 0 := quietTotal lo hi s true 4 le_rfl le_rfl
  have far : ∀ c, s.total r 4 true 4 2049 c = 0 := quietTotal lo hi s true 4 le_rfl (by decide)
  simp only [dead,far,Nat.mul_zero,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,zero,add_zero,zero_add]
  by_cases same : i = s.center
  · simp [same,show ¬ (if 4 < r.start then 4 else 4-r.start) ≥ 8 by omega,fifthPair]
    split <;> simp
  simp [same]

#print axioms fifthActivation
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
