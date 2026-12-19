import Mathlib
/-!
Finite geometric domination for the birth branching (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive, new names.

`birth_geom_sum`  : `0 <= d`, `2 d < 1` gives `sum_{n<N} (2d)^n <= 1/(1 - 2d)` for every `N`;
`birth_geom_five` : `0 <= d <= 1/5` gives `sum_{n<N} (2d)^n <= 5/3`;
`birth_step`      : `x (n+1) <= 2 d x n` for all `n` (with `0 <= d`) gives `x n <= (2d)^n x 0`;
`birth_total`     : with also `0 <= x 0` and `2 d < 1`, `sum_{n<N} x n <= x 0 / (1 - 2d)`;
`birth_total_five`: the instance `d <= 1/5`, `sum_{n<N} x n <= 5/3 x 0`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
noncomputable section

theorem birth_geom_sum {d : ℚ} (h0 : 0 ≤ d) (h1 : 2 * d < 1) (N : ℕ) :
    ∑ n ∈ range N, (2 * d) ^ n ≤ 1 / (1 - 2 * d) := by
  have hx : 0 < 1 - 2 * d := by linarith
  have h := geom_sum_mul (2 * d) N
  have hp : 0 ≤ (2 * d) ^ N := pow_nonneg (by linarith) N
  rw [le_div_iff₀ hx]
  nlinarith

theorem birth_geom_five {d : ℚ} (h0 : 0 ≤ d) (h1 : d ≤ 1 / 5) (N : ℕ) :
    ∑ n ∈ range N, (2 * d) ^ n ≤ 5 / 3 := by
  have hx : 0 < 1 - 2 * d := by linarith
  calc ∑ n ∈ range N, (2 * d) ^ n ≤ 1 / (1 - 2 * d) := birth_geom_sum h0 (by linarith) N
    _ ≤ 5 / 3 := by
      rw [div_le_iff₀ hx]
      linarith

theorem birth_step {d : ℚ} (h0 : 0 ≤ d) (x : ℕ → ℚ) (hs : ∀ n, x (n + 1) ≤ 2 * d * x n) (n : ℕ) :
    x n ≤ (2 * d) ^ n * x 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc x (n + 1) ≤ 2 * d * x n := hs n
      _ ≤ 2 * d * ((2 * d) ^ n * x 0) := mul_le_mul_of_nonneg_left ih (by linarith)
      _ = (2 * d) ^ (n + 1) * x 0 := by ring

theorem birth_total {d : ℚ} (h0 : 0 ≤ d) (h1 : 2 * d < 1) (x : ℕ → ℚ)
    (hs : ∀ n, x (n + 1) ≤ 2 * d * x n) (hx0 : 0 ≤ x 0) (N : ℕ) :
    ∑ n ∈ range N, x n ≤ x 0 / (1 - 2 * d) := by
  calc ∑ n ∈ range N, x n ≤ ∑ n ∈ range N, (2 * d) ^ n * x 0 :=
        Finset.sum_le_sum (fun n _ => birth_step h0 x hs n)
    _ = (∑ n ∈ range N, (2 * d) ^ n) * x 0 := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 / (1 - 2 * d) * x 0 := mul_le_mul_of_nonneg_right (birth_geom_sum h0 h1 N) hx0
    _ = x 0 / (1 - 2 * d) := by ring

theorem birth_total_five {d : ℚ} (h0 : 0 ≤ d) (h1 : d ≤ 1 / 5) (x : ℕ → ℚ)
    (hs : ∀ n, x (n + 1) ≤ 2 * d * x n) (hx0 : 0 ≤ x 0) (N : ℕ) :
    ∑ n ∈ range N, x n ≤ 5 / 3 * x 0 := by
  calc ∑ n ∈ range N, x n ≤ ∑ n ∈ range N, (2 * d) ^ n * x 0 :=
        Finset.sum_le_sum (fun n _ => birth_step h0 x hs n)
    _ = (∑ n ∈ range N, (2 * d) ^ n) * x 0 := (Finset.sum_mul _ _ _).symm
    _ ≤ 5 / 3 * x 0 := mul_le_mul_of_nonneg_right (birth_geom_five h0 h1 N) hx0

#print axioms birth_total
#print axioms birth_total_five
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
