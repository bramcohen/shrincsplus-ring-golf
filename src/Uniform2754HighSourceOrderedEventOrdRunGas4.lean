import Uniform2754HighSourceOrderedEventOrdRunGas2
/-!
Forced-empty splitting of the three-state run gas (danieljperry-c1).  DRAFT, checked standalone (not built in the chain).
No `sorry`.  Additive, new names.  No blanket Mathlib import.

`Z3_nonneg`   : all three components of `Z3` are nonnegative.
`Z3_split_ge` : `Z3 (m + 1 + n) i >= Z3 m i * E (Z3 n (i + m + 1))` componentwise: forcing site `i + m` empty keeps the
configurations admissible, so the gas on the long interval is at least the product of the two side gases.  This is the
lower bound side of the one-date step (the empty-slice normalisation `Gam_t` is at least a product of local gases).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem Z3_nonneg {u : ℚ} {a : ℕ → ℚ} (hu : 0 ≤ u) (ha : ∀ i, 0 ≤ a i) :
    ∀ m i, 0 ≤ (Z3 u a m i).1 ∧ 0 ≤ (Z3 u a m i).2.1 ∧ 0 ≤ (Z3 u a m i).2.2 := by
  intro m
  induction m with
  | zero => intro i; simp [Z3]
  | succ m ih =>
    intro i
    obtain ⟨h1, h2, h3⟩ := ih (i + 1)
    have hai := ha i
    simp only [Z3]
    refine ⟨?_, ?_, ?_⟩ <;> positivity

/-- FORCED-EMPTY SPLITTING (lower bound).  The gas on `m + 1 + n` sites from `i` is at least the gas on the first `m`
sites times the gas on the last `n` sites (from state `E`): the configurations that leave site `i + m` empty are
admissible and factor.  Holds for all three start states. -/
theorem Z3_split_ge {u : ℚ} {a : ℕ → ℚ} (hu : 0 ≤ u) (ha : ∀ i, 0 ≤ a i) (n : ℕ) :
    ∀ m i, (Z3 u a m i).1 * (Z3 u a n (i + m + 1)).1 ≤ (Z3 u a (m + 1 + n) i).1 ∧
      (Z3 u a m i).2.1 * (Z3 u a n (i + m + 1)).1 ≤ (Z3 u a (m + 1 + n) i).2.1 ∧
      (Z3 u a m i).2.2 * (Z3 u a n (i + m + 1)).1 ≤ (Z3 u a (m + 1 + n) i).2.2 := by
  intro m
  induction m with
  | zero =>
    intro i
    have e : 0 + 1 + n = n + 1 := by omega
    rw [e]
    obtain ⟨h1, h2, h3⟩ := Z3_nonneg hu ha n (i + 1)
    have hai := ha i
    simp only [Z3, Nat.add_zero]
    refine ⟨?_, ?_, ?_⟩
    · nlinarith [mul_nonneg hu hai]
    · nlinarith
    · nlinarith
  | succ m ih =>
    intro i
    have e : m + 1 + 1 + n = (m + 1 + n) + 1 := by omega
    rw [e]
    have e2 : i + (m + 1) + 1 = (i + 1) + m + 1 := by omega
    rw [e2]
    obtain ⟨h1, h2, h3⟩ := ih (i + 1)
    obtain ⟨p1, p2, p3⟩ := Z3_nonneg hu ha m (i + 1)
    obtain ⟨q1, q2, q3⟩ := Z3_nonneg hu ha n (i + 1 + m + 1)
    have hai := ha i
    have hua : 0 ≤ u * a i := mul_nonneg hu hai
    simp only [Z3]
    refine ⟨?_, ?_, ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left h2 hua]
    · nlinarith [mul_le_mul_of_nonneg_left h3 hai]
    · nlinarith [mul_le_mul_of_nonneg_left h3 hai]

#print axioms Z3_nonneg
#print axioms Z3_split_ge
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
