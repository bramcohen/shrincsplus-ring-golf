import RetainRearOptions2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.RearGeometry2752
open Contacts Finset
open _root_.Short2755.Primary.RootGame.Alias29.Geometry (size)
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem strip_clip {H M L x : ℤ} (hp : 0 < H) (he : M*H = 128)
    (hl : L*H = 256) :
    (min 768 ((2*x+1)*H) - max 512 ((2*x-1)*H)).toNat =
      if L ≤ x ∧ x ≤ L+M then
        (if x = L ∨ x = L+M then H else 2*H).toNat else 0 := by
  have hm : 1 ≤ M := by
    by_contra! bad
    have := mul_nonpos_of_nonpos_of_nonneg (show M ≤ 0 by omega) hp.le
    omega
  have hh := mul_le_mul_of_nonneg_right hm hp.le
  split
  · rename_i h
    by_cases lo : x = L
    · subst x
      rw [if_pos (Or.inl rfl), min_eq_right (by linarith), max_eq_left (by linarith)]
      congr 1
      linarith
    by_cases hi : x = L+M
    · subst x
      rw [if_pos (Or.inr rfl), min_eq_left (by linarith), max_eq_right (by linarith)]
      congr 1
      linarith
    have a := mul_le_mul_of_nonneg_right (show L+1 ≤ x by omega) hp.le
    have b := mul_le_mul_of_nonneg_right (show x+1 ≤ L+M by omega) hp.le
    rw [if_neg (by omega), min_eq_right (by linarith), max_eq_right (by linarith)]
    congr 1
    ring
  · apply Int.toNat_of_nonpos
    have a := min_le_left (768 : ℤ) ((2*x+1)*H)
    have b := min_le_right (768 : ℤ) ((2*x+1)*H)
    have c := le_max_left (512 : ℤ) ((2*x-1)*H)
    have d := le_max_right (512 : ℤ) ((2*x-1)*H)
    rcases (show x+1 ≤ L ∨ L+M+1 ≤ x by omega) with e|e <;>
      have := mul_le_mul_of_nonneg_right e hp.le <;> linarith

theorem double_last {j : ℕ} (hj : 0 < j) : size j = 2 * last j := by
  cases j with
  | zero => omega
  | succ k => rw [last_succ, size, size, pow_succ, mul_comm]

theorem quarter_span {j : ℕ} (hj : 2 ≤ j) :
    last j = 2 * last (j-1) := by
  rw [← double_last (by omega)]
  cases j with
  | zero => omega
  | succ k => exact last_succ k

end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.RearGeometry2752
