import TrioProjection
namespace Short2755.Primary.Trio.Joint
open Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1000

theorem projectZero (x y L : ℕ) (hy : 0 < y ∧ y < 2048) (hl : L ≤ 64)
    (δ e v : ℤ) (hd : δ=1 ∨ δ= -1 ∨ δ=2 ∨ δ= -2)
    (he : -1 ≤ e ∧ e ≤ 1) (hv : 0 ≤ v ∧ v < L)
    (eq : ((x:ℤ)-y)%2049 = (δ*L+e-v)%2049) :
    (area x L y).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro u hu
  obtain ⟨h,ha⟩ := mem_filter.mp hu
  have t := spacing hy (Nat.mod_lt _ (by decide)) ha
  rw [mem_range] at h
  have s : (((((x+u)%2049:ℕ):ℤ)-y)%2049) = (δ*L+e-v+u)%2049 := by omega
  rw [s] at t
  rcases hd with rfl|rfl|rfl|rfl <;> norm_num at * <;> omega

theorem projectPrices :
    (∀ j < 44, 11 ≤ j → (((2^j+2048)/2049*8 : ℕ) : ℚ)/(2*2^j) ≤ 8/4096) ∧
    (∀ j < 11, 8 ≤ j → (((2^j+255)/256*2 : ℕ) : ℚ)/(2*2^j) ≤ 8/2048) := by
  decide +kernel

theorem projectOther (x y : ℕ) (hy : y < 2049) :
    ((area x (16*2^43) y).card:ℚ)/(30*2^43) ≤ 8/3840 := by
  apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr (long _ _ _ hy)) (by norm_num)).trans
  decide +kernel

theorem projectRate (x y j : ℕ) (hy : 0 < y ∧ y < 2048) (hj : j < 44)
    (δ e v : ℤ) (hd : δ=1 ∨ δ= -1 ∨ δ=2 ∨ δ= -2)
    (he : -1 ≤ e ∧ e ≤ 1) (hv : 0 ≤ v ∧ v < (2:ℤ)^j)
    (eq : ((x:ℤ)-y)%2049 = (δ*2^j+e-v)%2049) :
    ((area x (2^j) y).card:ℚ)/(2*2^j) ≤
      if j < 7 then 0 else if 11 ≤ j then 8/4096 else
      if j = 7 ∧ ¬(δ=1 ∨ δ= -1) then 16/2048 else 8/2048 := by
  split
  · rename_i h
    have hL : (2:ℕ)^j ≤ 64 := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (show j ≤ 6 by omega)
    rw [projectZero _ _ _ hy hL δ e v hd he (by push_cast; exact hv) (by push_cast; exact eq)]
    norm_num
  split
  · rename_i h
    apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr (long _ _ _ (show y < 2049 by omega))) (by positivity)).trans
    exact projectPrices.1 _ hj h
  by_cases b : j=7
  · subst j
    split
    · apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr (short _ _ _)) (by norm_num)).trans
      decide +kernel
    · have u := endpoint x y hy δ e v (by tauto) he (by norm_num at hv; exact hv) (by norm_num at eq; exact eq)
      apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr u) (by norm_num)).trans
      decide +kernel
  rw [if_neg (by tauto)]
  apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr (short _ _ _)) (by positivity)).trans
  exact projectPrices.2 _ (by omega) (by omega)
#print axioms projectOther
#print axioms projectRate
end Short2755.Primary.Trio.Joint
