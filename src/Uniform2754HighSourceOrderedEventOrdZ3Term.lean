import Uniform2754HighSourceOrderedEventOrdRunGas2
/-!
The three-state run gas with a general terminal vector, and the forced-occupied end site (amine).  DRAFT, UNTESTED (not built).
No `sorry`.  Additive, new names.  Imports OrdRunGas2 only.

`Z3t u a t m i` is `Z3` with the base case `t` instead of `(1, 0, 1)` (so `Z3 = Z3t (1, 0, 1)` by `rfl` on the recursion).
`Z3t_le` is `Z3_le` for a terminal vector `t` at the terminal index `e = i + m`: if the terminal vector satisfies the three
certificate clauses at the index `e` (`E <= 1`, `O1 * f e <= a e * th (e+1)`, `O2 <= th e`) then the same clauses hold along the whole line
with the same site hypotheses `hO`, `hE`.
`Z3t_forced_end` : a virtual end site of activity `1` that is FORCED occupied (only its occupied branches) has terminal vector `(0, 1, 1)`;
its clauses hold with `f e <= th (e+1)` and `1 <= th e` (e.g. `f e = th e = 1`), with NO empty branch `1 + ...` required at the end site.
This is the end-of-line closure for a cut site `c` that is itself occupied: `Z_first_k <= a_c * th * Pf`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

def Z3t (u : ℚ) (a : ℕ → ℚ) (t : ℚ × ℚ × ℚ) : ℕ → ℕ → ℚ × ℚ × ℚ
  | 0, _ => t
  | m + 1, i =>
    ((Z3t u a t m (i + 1)).1 + u * a i * (Z3t u a t m (i + 1)).2.1,
      a i * (Z3t u a t m (i + 1)).2.2,
      (Z3t u a t m (i + 1)).1 + a i * (Z3t u a t m (i + 1)).2.2)

theorem Z3t_le {u : ℚ} {a f th : ℕ → ℚ} (hu : 0 ≤ u) (ha : ∀ i, 0 ≤ a i) (hf : ∀ i, 1 ≤ f i)
    (hth : ∀ i, 1 ≤ th i)
    (hO : ∀ i, 1 + a i * th (i + 1) ≤ th i * f i)
    (hE : ∀ i, f (i + 1) + u * a i * a (i + 1) * th (i + 2) ≤ f i * f (i + 1))
    (t : ℚ × ℚ × ℚ) (e : ℕ) (ht0 : 0 ≤ t.1) (ht1 : 0 ≤ t.2.1) (ht2 : 0 ≤ t.2.2)
    (hte : t.1 ≤ 1) (hto1 : t.2.1 * f e ≤ a e * th (e + 1)) (hto2 : t.2.2 ≤ th e) :
    ∀ m i, i + m = e →
      0 ≤ (Z3t u a t m i).1 ∧ 0 ≤ (Z3t u a t m i).2.1 ∧ 0 ≤ (Z3t u a t m i).2.2 ∧
      (Z3t u a t m i).1 ≤ Pf f m i ∧
      (Z3t u a t m i).2.1 * f i ≤ a i * th (i + 1) * Pf f m i ∧
      (Z3t u a t m i).2.2 ≤ th i * Pf f m i := by
  intro m
  induction m with
  | zero =>
    intro i hi
    have hie : i = e := by omega
    subst hie
    simp only [Z3t, Pf, mul_one]
    exact ⟨ht0, ht1, ht2, hte, hto1, hto2⟩
  | succ m ih =>
    intro i hi
    obtain ⟨hE0, hO10, hO20, hEb, hO1b, hO2b⟩ := ih (i + 1) (by omega)
    have hP := Pf_pos hf m (i + 1)
    have hfi : 0 < f i := by linarith [hf i]
    have hfi1 : 0 < f (i + 1) := by linarith [hf (i + 1)]
    have hai := ha i
    have hua : 0 ≤ u * a i := mul_nonneg hu hai
    simp only [Z3t, Pf]
    refine ⟨by positivity, by positivity, by positivity, ?_, ?_, ?_⟩
    · have h1 : u * a i * ((Z3t u a t m (i + 1)).2.1 * f (i + 1)) ≤
          u * a i * (a (i + 1) * th (i + 2) * Pf f m (i + 1)) :=
        mul_le_mul_of_nonneg_left hO1b hua
      have h2 : f (i + 1) * (Z3t u a t m (i + 1)).1 ≤ f (i + 1) * Pf f m (i + 1) :=
        mul_le_mul_of_nonneg_left hEb hfi1.le
      have h3 : (f (i + 1) + u * a i * a (i + 1) * th (i + 2)) * Pf f m (i + 1) ≤
          f i * f (i + 1) * Pf f m (i + 1) := mul_le_mul_of_nonneg_right (hE i) hP.le
      have h4 : f (i + 1) * ((Z3t u a t m (i + 1)).1 + u * a i * (Z3t u a t m (i + 1)).2.1) ≤
          f (i + 1) * (f i * Pf f m (i + 1)) := by nlinarith
      exact le_of_mul_le_mul_left h4 hfi1
    · have h1 : a i * (Z3t u a t m (i + 1)).2.2 ≤ a i * (th (i + 1) * Pf f m (i + 1)) :=
        mul_le_mul_of_nonneg_left hO2b hai
      nlinarith
    · have h1 : a i * (Z3t u a t m (i + 1)).2.2 ≤ a i * (th (i + 1) * Pf f m (i + 1)) :=
        mul_le_mul_of_nonneg_left hO2b hai
      have h2 : (1 + a i * th (i + 1)) * Pf f m (i + 1) ≤ th i * f i * Pf f m (i + 1) :=
        mul_le_mul_of_nonneg_right (hO i) hP.le
      nlinarith

/-- the forced-occupied end site of activity `1`: terminal vector `(0, 1, 1)`, clauses hold when `f e <= th (e+1)` and `1 <= th e` -/
theorem Z3t_forced_end {u : ℚ} {a f th : ℕ → ℚ} (hu : 0 ≤ u) (ha : ∀ i, 0 ≤ a i) (hf : ∀ i, 1 ≤ f i)
    (hth : ∀ i, 1 ≤ th i)
    (hO : ∀ i, 1 + a i * th (i + 1) ≤ th i * f i)
    (hE : ∀ i, f (i + 1) + u * a i * a (i + 1) * th (i + 2) ≤ f i * f (i + 1))
    (e : ℕ) (hae : a e = 1) (hfe : f e ≤ th (e + 1)) :
    ∀ m i, i + m = e →
      (Z3t u a (0, 1, 1) m i).2.2 ≤ th i * Pf f m i := by
  intro m i hi
  have := Z3t_le hu ha hf hth hO hE (0, 1, 1) e (le_refl _) zero_le_one zero_le_one zero_le_one
    (by simpa [hae] using hfe) (hth e) m i hi
  exact this.2.2.2.2.2

#print axioms Z3t_le
#print axioms Z3t_forced_end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
