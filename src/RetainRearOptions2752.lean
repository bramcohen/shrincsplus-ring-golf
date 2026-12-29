import RetainRearGeometry2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.RearGeometry2752
open Contacts Finset
open _root_.Short2755.Primary.RootGame.Alias29.Geometry (size)
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem half_step {j : ℕ} (h : j ≤ 8) : half j = 2 * half (j+1) := by
  unfold half size
  rw [show 9-j = 9-(j+1)+1 by omega, pow_succ, mul_comm]

theorem last_succ (j : ℕ) : last (j+1) = size j := by
  unfold last size
  rw [pow_succ, Int.mul_ediv_cancel _ (by decide : (2 : ℤ) ≠ 0)]

theorem last_nonneg (j : ℕ) : 0 ≤ last j := by
  cases j with
  | zero => norm_num [last,size]
  | succ j =>
    rw [last_succ]
    unfold size
    positivity

theorem endpoints (j : ℕ) (hu : j ≤ 8) :
    options 8 j ((half j).toNat - 2) = {0,last j} := by
  have a := half_pos (j+1)
  have b := half_step hu
  have c := last_nonneg j
  rw [options_eq _ _ hu]
  ext x
  simp only [mem_filter, mem_Icc, mem_insert, mem_singleton]
  split <;> omega

theorem interior (j : ℕ) (hu : j < 8) :
    options 8 (j+1) ((half j).toNat - 2) = Icc 1 (size j-1) := by
  have a := half_pos (j+1+1)
  have b := half_step (j := j+1) hu
  have c := half_step (Nat.le_of_lt hu)
  rw [options_eq (j+1) _ hu, last_succ]
  ext x
  simp only [mem_filter, mem_Icc]
  split <;> omega

theorem endpoint_count (j : ℕ) (hu : j ≤ 8) :
    (options 8 j ((half j).toNat - 2)).card = if j = 0 then 1 else 2 := by
  rw [endpoints j hu]
  cases j with
  | zero => norm_num [last,size]
  | succ j =>
    have h : 0 < size j := by unfold size; positivity
    simp [last_succ, ne_of_lt h]

theorem interior_count (j : ℕ) (hu : j < 8) :
    (options 8 (j+1) ((half j).toNat - 2)).card = 2^j-1 := by
  rw [interior j hu, Int.card_Icc]
  have h : size j = ((2^j : ℕ) : ℤ) := by simp [size]
  rw [h]
  omega

end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.RearGeometry2752
