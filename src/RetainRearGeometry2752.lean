import Alias29PinFlexSelect

namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.RearGeometry2752
open Contacts Finset
open _root_.Short2755.Primary.RootGame.Alias29.Geometry (size)
set_option autoImplicit false
set_option maxHeartbeats 1400000

def half (j : ℕ) := size (9-j)
def last (j : ℕ) := size j / 2

theorem half_pos (j : ℕ) : 0 < half j := by
  unfold half size
  positivity

theorem last_mul {j : ℕ} (hj : 0 < j) (hu : j ≤ 8) :
    last j * half j = 256 := by
  have eq : size j = size (j-1) * 2 := by
    unfold size
    rw [← pow_succ, Nat.sub_add_cancel hj]
  rw [last, eq, Int.mul_ediv_cancel _ (by decide : (2 : ℤ) ≠ 0)]
  unfold half size
  rw [← pow_add, show j-1+(9-j) = 8 by omega]
  norm_num

private theorem clipped {H M x : ℤ} (hp : 0 < H) (he : M*H = 256)
    (hx : 0 ≤ x) (hy : x ≤ M) :
    min 512 ((2*x+1)*H) - max 0 ((2*x-1)*H) =
      if x = 0 ∨ x = M then H else 2*H := by
  have hm : 1 ≤ M := by
    by_contra! bad
    have := mul_nonpos_of_nonpos_of_nonneg (show M ≤ 0 by omega) hp.le
    omega
  have hh : H ≤ 256 := by
    have := mul_le_mul_of_nonneg_right hm hp.le
    linarith
  by_cases lo : x = 0
  · subst x
    rw [if_pos (Or.inl rfl), min_eq_right (by linarith), max_eq_left (by linarith)]
    ring
  by_cases hi : x = M
  · subst x
    rw [if_pos (Or.inr rfl), min_eq_left (by linarith), max_eq_right (by linarith)]
    linarith
  have a := mul_le_mul_of_nonneg_right (show 1 ≤ x by omega) hp.le
  have b := mul_le_mul_of_nonneg_right (show x+1 ≤ M by omega) hp.le
  rw [if_neg (by omega), min_eq_right (by linarith), max_eq_right (by linarith)]
  ring

theorem amount_eq {j : ℕ} (hu : j ≤ 8) {x : ℤ} (hx : x ∈ Icc 0 (last j)) :
    Wave.amount 512 10 j x =
      (if x = 0 ∨ x = last j then half j else 2*half j).toNat := by
  obtain ⟨ha,hb⟩ := mem_Icc.mp hx
  by_cases hj : j = 0
  · subst j
    norm_num [last, size] at hb
    rw [show x = 0 by omega]
    norm_num [Wave.amount, half, size]
  unfold Wave.amount
  rw [show 10-j-1 = 9-j by omega]
  exact congrArg Int.toNat (clipped (half_pos j) (last_mul (by omega) hu) ha hb)

theorem options_eq (j n : ℕ) (hu : j ≤ 8) :
    options 8 j n =
      (Icc (0 : ℤ) (last j)).filter fun x =>
        (if x = 0 ∨ x = last j then half j else 2*half j).toNat - 2 = n := by
  unfold options
  apply filter_congr
  intro x hx
  rw [amount_eq hu hx]
  norm_num

end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.RearGeometry2752
