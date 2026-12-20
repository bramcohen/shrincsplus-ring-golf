import Uniform2754ChainWarmProofTraceShadowSchema

namespace WarmCore.Intake.Shadow
set_option exponentiation.threshold 2048

def RootTests (P : Pages) (u : ℕ) (r : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ k i, 0 < k+i → k+i ≤ 28 →
    r (k+i) k 0 ≤ tableWord P 0 ⟨k,i,0,0,0,0,0⟩ 0 * ((k+i).factorial * (u-1)^(k+i) * 2^52)

theorem root_compare {u m r y : ℕ} (hu : 1 < u)
    (h : r ≤ y * (m.factorial * (u-1)^m * 2^52)) :
    ((r : ℚ)*2^192/2^500) / ((m.factorial : ℚ) * ((u : ℚ)-1)^m) ≤ (y : ℚ)/2^256 := by
  have hf : (0 : ℚ) < m.factorial := by exact_mod_cast Nat.factorial_pos _
  have h1 : (0 : ℚ) < (u : ℚ)-1 := sub_pos.mpr (by exact_mod_cast hu)
  have hh : (r : ℚ) ≤ (y : ℚ) * (m.factorial * ((u : ℚ)-1)^m * 2^52) := by
    have he : (u : ℚ)-1 = ((u-1 : ℕ) : ℚ) := (Nat.cast_sub (by omega : 1 ≤ u)).symm.trans
      (by simp)
    rw [he]
    exact_mod_cast h
  calc
    _ ≤ ((y : ℚ) * (m.factorial * ((u : ℚ)-1)^m * 2^52) * 2^192 / 2^500) /
        ((m.factorial : ℚ) * ((u : ℚ)-1)^m) := by
      apply div_le_div_of_nonneg_right _ (mul_pos hf (pow_pos h1 _)).le
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh (by norm_num)) (by norm_num)
    _ = _ := by field_simp

theorem checked_root (P : Pages) (S : Stream)
    (zero : ∀ l k F, k ≤ l → l ≤ 28 → F ≠ 0 → S.digit l k F = 0)
    (test : RootTests P S.u S.digit) (z : Cell) :
    Below 28 z.size (S.seed z) (tableQ P (2^256) 0 z) := by
  obtain ⟨k,i,g,c,F,G,C⟩ := z
  intro d hd
  have hn : 0 ≤ tableQ P (2^256) 0 ⟨k,i,g,c,F,G,C⟩ d :=
    div_nonneg (Nat.cast_nonneg _) (by norm_num)
  simp only [Stream.seed, rootK, rootDigit, Cell.size] at hd ⊢
  split
  · subst d
    split
    · rw [zero_div]; exact hn
    next h =>
      simp at h
      obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,hne⟩ := h
      by_cases hf : F = 0
      · subst F
        simpa only [Nat.add_zero, tableQ] using root_compare S.hu (test k i (by omega) (by omega))
      · rw [zero _ _ _ (by omega) (by omega) hf, Nat.cast_zero, zero_mul, zero_div, zero_div]
        exact hn
  · exact hn

#print axioms checked_root
end WarmCore.Intake.Shadow
