import Uniform2754HighSourceOrderedEventOrdRunGas4
/-!
Monotonicity of the three-state run gas in the activities (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.
Imports OrdRunGas4 (for `Z3_nonneg`, which imports OrdRunGas2).

`Z3_mono_act` : if `0 <= u` and `0 <= a i <= b i` for all `i`, then every component of `Z3 u a m i` is at most the same component of `Z3 u b m i`.
This is the comparison used when a real gas is dominated by a gas with larger activities (inflated activities, a pure gas upper bound),
and it contains `Z3_zero_first_le` (zeroing) as the special case `b = a`, `a := update a i 0`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem Z3_mono_act {u : ℚ} {a b : ℕ → ℚ} (hu : 0 ≤ u) (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i ≤ b i) :
    ∀ m i, (Z3 u a m i).1 ≤ (Z3 u b m i).1 ∧ (Z3 u a m i).2.1 ≤ (Z3 u b m i).2.1 ∧
      (Z3 u a m i).2.2 ≤ (Z3 u b m i).2.2 := by
  have hb : ∀ i, 0 ≤ b i := fun i => le_trans (ha i) (hab i)
  intro m
  induction m with
  | zero => intro i; simp [Z3]
  | succ m ih =>
    intro i
    obtain ⟨h1, h2, h3⟩ := ih (i + 1)
    obtain ⟨n1, n2, n3⟩ := Z3_nonneg hu ha m (i + 1)
    have e : ∀ c : ℕ → ℚ, Z3 u c (m + 1) i =
        ((Z3 u c m (i + 1)).1 + u * c i * (Z3 u c m (i + 1)).2.1, c i * (Z3 u c m (i + 1)).2.2,
          (Z3 u c m (i + 1)).1 + c i * (Z3 u c m (i + 1)).2.2) := fun c => rfl
    rw [e a, e b]
    have hua : 0 ≤ u * a i := mul_nonneg hu (ha i)
    have hub : u * a i ≤ u * b i := mul_le_mul_of_nonneg_left (hab i) hu
    have m1 : u * a i * (Z3 u a m (i + 1)).2.1 ≤ u * b i * (Z3 u b m (i + 1)).2.1 :=
      mul_le_mul hub h2 n2 (mul_nonneg hu (hb i))
    have m2 : a i * (Z3 u a m (i + 1)).2.2 ≤ b i * (Z3 u b m (i + 1)).2.2 :=
      mul_le_mul (hab i) h3 n3 (hb i)
    refine ⟨?_, m2, ?_⟩
    · show (Z3 u a m (i + 1)).1 + u * a i * (Z3 u a m (i + 1)).2.1 ≤ (Z3 u b m (i + 1)).1 + u * b i * (Z3 u b m (i + 1)).2.1
      linarith
    · show (Z3 u a m (i + 1)).1 + a i * (Z3 u a m (i + 1)).2.2 ≤ (Z3 u b m (i + 1)).1 + b i * (Z3 u b m (i + 1)).2.2
      linarith

#print axioms Z3_mono_act
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
