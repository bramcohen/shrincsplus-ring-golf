import Uniform2754HighSourceOrderedEventOrdRunGas4
/-!
The three-state run gas never decreases when a site is appended.  DRAFT, UNTESTED (not built).  No `sorry`.
Additive, new names.  Imports Dan's `OrdRunGas4` (so `Z3`, `Z3_nonneg`).

`Z3 u a m i = (E, O1, O2)` is the gas of the `m` sites from `i` on, given the previous site is empty / first of a run / later in a run.
Appending the site `i + m` (any activity `a >= 0`) can only add configurations (leave the new site empty):

* `Z3_succ_eq`, `Z3_zero_eq` : the defining equations, by `rfl` (so the induction never unfolds `Z3` beyond one step).
* `Z3_mono_len` : `Z3 m i <= Z3 (m + 1) i` componentwise.
* `Z3_E_mono`   : `(Z3 m i).1 <= (Z3 (m + k) i).1` for every `k`.

Use: the exact-line cut of the one-date step, `E(line) <= E(line ++ [x])`, so a bound on the extended list bounds `E(line)`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem Z3_succ_eq (u : ℚ) (a : ℕ → ℚ) (m i : ℕ) :
    Z3 u a (m + 1) i = ((Z3 u a m (i + 1)).1 + u * a i * (Z3 u a m (i + 1)).2.1,
      a i * (Z3 u a m (i + 1)).2.2, (Z3 u a m (i + 1)).1 + a i * (Z3 u a m (i + 1)).2.2) := rfl

theorem Z3_zero_eq (u : ℚ) (a : ℕ → ℚ) (i : ℕ) : Z3 u a 0 i = (1, 0, 1) := rfl

theorem Z3_mono_len {u : ℚ} {a : ℕ → ℚ} (hu : 0 ≤ u) (ha : ∀ i, 0 ≤ a i) :
    ∀ m i, (Z3 u a m i).1 ≤ (Z3 u a (m + 1) i).1 ∧ (Z3 u a m i).2.1 ≤ (Z3 u a (m + 1) i).2.1 ∧
      (Z3 u a m i).2.2 ≤ (Z3 u a (m + 1) i).2.2 := by
  intro m
  induction m with
  | zero =>
    intro i
    have hai := ha i
    have hua := mul_nonneg hu hai
    rw [Z3_succ_eq u a 0 i, Z3_zero_eq u a i, Z3_zero_eq u a (i + 1)]
    dsimp only
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  | succ m ih =>
    intro i
    obtain ⟨h1, h2, h3⟩ := ih (i + 1)
    have hai := ha i
    have hua := mul_nonneg hu hai
    rw [Z3_succ_eq u a (m + 1) i, Z3_succ_eq u a m i]
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · have := mul_le_mul_of_nonneg_left h2 hua
      linarith
    · exact mul_le_mul_of_nonneg_left h3 hai
    · have := mul_le_mul_of_nonneg_left h3 hai
      linarith

theorem Z3_E_mono {u : ℚ} {a : ℕ → ℚ} (hu : 0 ≤ u) (ha : ∀ i, 0 ≤ a i) (i m : ℕ) :
    ∀ k, (Z3 u a m i).1 ≤ (Z3 u a (m + k) i).1 := by
  intro k
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact le_trans ih (Z3_mono_len hu ha (m + k) i).1

#print axioms Z3_succ_eq
#print axioms Z3_zero_eq
#print axioms Z3_mono_len
#print axioms Z3_E_mono
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
