import Uniform2754IncompleteD1FifthNumbers

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

theorem fifthCollect (q a b : ℕ) (ha : a ≤ q) (stay wait : ℕ → ℚ) :
    (∑ c ∈ range (q+1),
      (stay c * (if (c,min c 1) = (a,b) then 1 else 0) +
       wait c * (if (c+2,1) = (a,b) then 1 else 0))) =
      if b = min a 1 then stay a + (if 2 ≤ a then wait (a-2) else 0) else 0 := by
  rw [sum_add_distrib]
  have idle : (∑ c ∈ range (q+1), stay c * (if (c,min c 1) = (a,b) then 1 else 0)) =
      if b = min a 1 then stay a else 0 := by
    rw [sum_eq_single_of_mem a (mem_range.mpr (Nat.lt_succ_of_le ha))]
    · simp [eq_comm]
    intro c _ ne
    simp [ne]
  rw [idle]
  by_cases h : 2 ≤ a
  · rw [sum_eq_single_of_mem (a-2) (mem_range.mpr (by omega))]
    · simp [h,Nat.sub_add_cancel h,min_eq_right (by omega : 1 ≤ a),eq_comm]
      split <;> simp
    intro c _ ne
    simp [show c+2 ≠ a by omega]
  have ne (c : ℕ) : c+2 ≠ a := by omega
  simp [ne,h]

#print axioms fifthCollect
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
