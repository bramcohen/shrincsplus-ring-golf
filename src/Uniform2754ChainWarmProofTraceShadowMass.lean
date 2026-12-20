import Uniform2754ChainWarmProofTraceShadowPoly

namespace WarmCore.Intake.Shadow.AgePoly
open Finset
set_option exponentiation.threshold 2048

theorem pack_mass {a b c C d : ℕ} (ha : a ≤ 2048) (hb : b ≤ 2048)
    (hc : C ≤ c) (hd : c+d ≤ 28) : pack a b c C d 1 ≤ 2^392 := by
  have ho : (1+2*1 : ℕ)^(c-C) * (1+4*1)^C ≤ 5^c := by
    calc
      _ ≤ 5^(c-C) * 5^C :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
      _ = _ := by rw [← pow_add, Nat.sub_add_cancel hc]
  unfold pack
  rw [mul_assoc (a^c)]
  calc
    _ ≤ a^c * 5^c * (a+b*1)^d :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ho)
    _ ≤ (2^14)^c * (2^14)^d := by
      rw [← mul_pow]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _)
    _ ≤ 2^392 := by
      rw [← pow_add, ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)

theorem factor_mass {b v : ℕ} (hb : b ≤ 2048) (hv : v ≤ 9) :
    b^v * (Nat.factorial 9 / v.factorial) ≤ 2^118 := by
  calc
    _ ≤ 2048^9 * Nat.factorial 9 := Nat.mul_le_mul
      ((Nat.pow_le_pow_left hb _).trans (Nat.pow_le_pow_right (by decide) hv))
      (Nat.div_le_self _ _)
    _ ≤ _ := by decide +kernel

theorem bound_sum {n : ℕ} {f : ℕ → ℕ} {A : ℕ} (hf : ∀ i < n, f i ≤ A) :
    ∑ i ∈ range n, f i ≤ n*A := by
  calc
    _ ≤ ∑ _i ∈ range n, A := sum_le_sum fun i hi => hf i (mem_range.mp hi)
    _ = _ := by simp

/-- Age pages have at most nineteen old choices on each of ten diagonals.
The scale is b^v times the factorial ratio. -/
theorem no_carry {n : ℕ} (hn : n ≤ 10) (len scale : ℕ → ℕ)
    (work : ℕ → ℕ → ℕ) (hl : ∀ v < n, len v ≤ 19)
    (hs : ∀ v < n, scale v ≤ 2^118)
    (hw : ∀ v < n, ∀ i < len v, work v i ≤ 2^440 * 2^392) :
    (∑ v ∈ range n, scale v * ∑ i ∈ range (len v), work v i) < 2^1024 := by
  have h (v : ℕ) (hv : v < n) :
      scale v * (∑ i ∈ range (len v), work v i) ≤ 2^118 * (19 * (2^440 * 2^392)) :=
    Nat.mul_le_mul (hs v hv) ((bound_sum (hw v hv)).trans (Nat.mul_le_mul_right _ (hl v hv)))
  exact lt_of_le_of_lt ((bound_sum h).trans (Nat.mul_le_mul_right _ hn)) (by decide +kernel)

#print axioms no_carry
#print axioms pack_mass
end WarmCore.Intake.Shadow.AgePoly
