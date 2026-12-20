import Uniform2754HighSourceOrderedEventOrdZ3Zero
import Uniform2754HighSourceOrderedEventOrdRunGas4
/-!
Zeroing the first activity never increases the gas (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.
Imports OrdZ3Zero (integrated) and OrdRunGas4 (for `Z3_nonneg`).

`Z3_zero_first_le` : with `b = Function.update a i 0` and `0 <= u`, `0 <= a`, all three components of `Z3 u b (m + 1) i` are at most
those of `Z3 u a (m + 1) i`.  This is the monotonicity used when the zeroed prefix gases `A^k` are compared: `Z(A^(k+1)) <= Z(A^k)`, so each
first-occupied term `Z(A^k) - Z(A^(k+1))` is nonnegative (`Z3_zero_first_term_nonneg`).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem Z3_zero_first_term_nonneg {u : ℚ} {a : ℕ → ℚ} (hu : 0 ≤ u) (ha : ∀ i, 0 ≤ a i) (m i : ℕ) :
    0 ≤ (Z3 u a (m + 1) i).1 - (Z3 u (Function.update a i 0) (m + 1) i).1 ∧
    0 ≤ (Z3 u a (m + 1) i).2.1 - (Z3 u (Function.update a i 0) (m + 1) i).2.1 ∧
    0 ≤ (Z3 u a (m + 1) i).2.2 - (Z3 u (Function.update a i 0) (m + 1) i).2.2 := by
  obtain ⟨e1, e2, e3⟩ := Z3_zero_first u a m i
  obtain ⟨_, h2, h3⟩ := Z3_nonneg hu ha m (i + 1)
  have hai := ha i
  refine ⟨?_, ?_, ?_⟩
  · have : 0 ≤ u * a i * (Z3 u a m (i + 1)).2.1 := by positivity
    linarith
  · have : 0 ≤ a i * (Z3 u a m (i + 1)).2.2 := by positivity
    linarith
  · have : 0 ≤ a i * (Z3 u a m (i + 1)).2.2 := by positivity
    linarith

theorem Z3_zero_first_le {u : ℚ} {a : ℕ → ℚ} (hu : 0 ≤ u) (ha : ∀ i, 0 ≤ a i) (m i : ℕ) :
    (Z3 u (Function.update a i 0) (m + 1) i).1 ≤ (Z3 u a (m + 1) i).1 ∧
    (Z3 u (Function.update a i 0) (m + 1) i).2.1 ≤ (Z3 u a (m + 1) i).2.1 ∧
    (Z3 u (Function.update a i 0) (m + 1) i).2.2 ≤ (Z3 u a (m + 1) i).2.2 := by
  obtain ⟨h1, h2, h3⟩ := Z3_zero_first_term_nonneg hu ha m i
  exact ⟨by linarith, by linarith, by linarith⟩

#print axioms Z3_zero_first_term_nonneg
#print axioms Z3_zero_first_le
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
