import Uniform2752HM1Balance

namespace Uniform2752.HM1Balance.PrefixFactor
open Finset
set_option autoImplicit false

theorem step_upper {m n d : ℕ} (hd : 0 < d)
    (M : Fin m → Fin n → ℕ) (x : Fin n → ℚ) (v : Fin n → ℕ)
    (h : ∀ j, x j ≤ v j) (i : Fin m) :
    (∑ j, (M i j : ℚ) * x j) / d ≤ (stepOp d M v i : ℚ) := by
  let a := ∑ j, M i j * v j
  have up : a ≤ d * ceildiv a d := by
    unfold ceildiv
    have h₁ := Nat.div_add_mod (a+d-1) d
    have h₂ := Nat.mod_lt (a+d-1) hd
    omega
  apply (div_le_iff₀ (by exact_mod_cast hd : (0 : ℚ) < d)).2
  calc
    _ ≤ ∑ j, (M i j : ℚ) * v j :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (Nat.cast_nonneg _)
    _ = (a : ℚ) := by simp [a]
    _ ≤ (d : ℚ) * (stepOp d M v i : ℚ) := by
      change (a : ℚ) ≤ (d : ℚ) * (ceildiv a d : ℚ)
      exact_mod_cast up
    _ = _ := mul_comm _ _

theorem pool_upper (sz : ℕ → ℕ) {d : ℕ} (hd : 0 < d)
    (M : ∀ b, Fin (sz b) → Fin (sz (b+1)) → ℕ)
    (src : ∀ b, Fin (sz b) → ℕ) (X : ∀ b, Fin (sz b) → ℚ)
    (k : ℕ) (top : ∀ i, X k i ≤ src k i)
    (step : ∀ b < k, ∀ i, X b i ≤ (src b i : ℚ) +
      (∑ j, (M b i j : ℚ) * X (b+1) j) / d) (i : Fin (sz 0)) :
    X 0 i ≤ (hornerEval sz d M src k i : ℚ) := by
  have go : ∀ n, n ≤ k → ∀ acc : Fin (sz n) → ℕ, (∀ j, X n j ≤ acc j) →
      X 0 i ≤ (hornerDown sz d M src n acc i : ℚ) := by
    intro n
    induction n with
    | zero =>
      intro _ acc h
      exact h i
    | succ n ih =>
      intro hn acc h
      rw [hornerDown]
      apply ih (by omega)
      intro j
      rw [Nat.cast_add]
      exact (step n (by omega) j).trans
        (add_le_add le_rfl (step_upper hd (M n) (X (n+1)) acc h j))
  exact go k le_rfl (src k) top

#print axioms step_upper
#print axioms pool_upper

end Uniform2752.HM1Balance.PrefixFactor
