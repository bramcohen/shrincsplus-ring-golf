import Uniform2754HighSourceOrderedEventOrdZ3Term
/-!
Terminal-vector facts for the three-state run gas (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.
Stacked on OrdZ3Term (branch bramcohen/amine-s1-OrdZ3Term); needs `0 <= u`, `0 <= a`.

* `Z3t_base_eq`  : `Z3t u a (1, 0, 1) m i = Z3 u a m i` (the old gas is the base-vector special case),
* `Z3t_mono_term`: if `t <= t'` componentwise and `t.2.1, t.2.2 >= 0`, then `Z3t u a t m i <= Z3t u a t' m i` componentwise
  (the recursion is monotone in the terminal vector),
* `forced_end_le_free_end` : the forced-occupied end vector `(0, 1, 1)` is below the free end vector `(1, 1, 2)` of a virtual end site of
  activity 1 (empty or occupied), so the forced-end line gas is at most the bracket's free-end line gas: the forced end can only tighten the bracket.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem Z3t_base_eq (u : ℚ) (a : ℕ → ℚ) : ∀ m i, Z3t u a (1, 0, 1) m i = Z3 u a m i := by
  intro m
  induction m with
  | zero => intro i; rfl
  | succ m ih =>
    intro i
    have e1 : Z3t u a (1, 0, 1) (m + 1) i =
        ((Z3t u a (1, 0, 1) m (i + 1)).1 + u * a i * (Z3t u a (1, 0, 1) m (i + 1)).2.1,
          a i * (Z3t u a (1, 0, 1) m (i + 1)).2.2,
          (Z3t u a (1, 0, 1) m (i + 1)).1 + a i * (Z3t u a (1, 0, 1) m (i + 1)).2.2) := rfl
    have e2 : Z3 u a (m + 1) i =
        ((Z3 u a m (i + 1)).1 + u * a i * (Z3 u a m (i + 1)).2.1, a i * (Z3 u a m (i + 1)).2.2,
          (Z3 u a m (i + 1)).1 + a i * (Z3 u a m (i + 1)).2.2) := rfl
    rw [e1, e2, ih (i + 1)]

theorem Z3t_mono_term {u : ℚ} {a : ℕ → ℚ} (hu : 0 ≤ u) (ha : ∀ i, 0 ≤ a i) {t t' : ℚ × ℚ × ℚ}
    (h1 : t.1 ≤ t'.1) (h2 : t.2.1 ≤ t'.2.1) (h3 : t.2.2 ≤ t'.2.2)
    (n2 : 0 ≤ t.2.1) (n3 : 0 ≤ t.2.2) (n1 : 0 ≤ t.1) :
    ∀ m i, (Z3t u a t m i).1 ≤ (Z3t u a t' m i).1 ∧ (Z3t u a t m i).2.1 ≤ (Z3t u a t' m i).2.1 ∧
      (Z3t u a t m i).2.2 ≤ (Z3t u a t' m i).2.2 ∧ 0 ≤ (Z3t u a t m i).1 ∧ 0 ≤ (Z3t u a t m i).2.1 ∧
      0 ≤ (Z3t u a t m i).2.2 := by
  intro m
  induction m with
  | zero => intro i; exact ⟨h1, h2, h3, n1, n2, n3⟩
  | succ m ih =>
    intro i
    obtain ⟨g1, g2, g3, p1, p2, p3⟩ := ih (i + 1)
    have hai := ha i
    have hua : 0 ≤ u * a i := mul_nonneg hu hai
    have e : ∀ s : ℚ × ℚ × ℚ, Z3t u a s (m + 1) i =
        ((Z3t u a s m (i + 1)).1 + u * a i * (Z3t u a s m (i + 1)).2.1, a i * (Z3t u a s m (i + 1)).2.2,
          (Z3t u a s m (i + 1)).1 + a i * (Z3t u a s m (i + 1)).2.2) := fun s => rfl
    rw [e t, e t']
    have m1 : u * a i * (Z3t u a t m (i + 1)).2.1 ≤ u * a i * (Z3t u a t' m (i + 1)).2.1 :=
      mul_le_mul_of_nonneg_left g2 hua
    have m2 : a i * (Z3t u a t m (i + 1)).2.2 ≤ a i * (Z3t u a t' m (i + 1)).2.2 :=
      mul_le_mul_of_nonneg_left g3 hai
    have q1 : 0 ≤ u * a i * (Z3t u a t m (i + 1)).2.1 := mul_nonneg hua p2
    have q2 : 0 ≤ a i * (Z3t u a t m (i + 1)).2.2 := mul_nonneg hai p3
    refine ⟨?_, m2, ?_, ?_, q2, ?_⟩ <;> dsimp only <;> linarith

theorem forced_end_le_free_end {u : ℚ} {a : ℕ → ℚ} (hu : 0 ≤ u) (ha : ∀ i, 0 ≤ a i) (m i : ℕ) :
    (Z3t u a (0, 1, 1) m i).1 ≤ (Z3t u a (1, 1, 2) m i).1 ∧
    (Z3t u a (0, 1, 1) m i).2.1 ≤ (Z3t u a (1, 1, 2) m i).2.1 ∧
    (Z3t u a (0, 1, 1) m i).2.2 ≤ (Z3t u a (1, 1, 2) m i).2.2 := by
  obtain ⟨a1, a2, a3, _⟩ := Z3t_mono_term hu ha (t := (0, 1, 1)) (t' := (1, 1, 2))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) m i
  exact ⟨a1, a2, a3⟩

#print axioms Z3t_base_eq
#print axioms Z3t_mono_term
#print axioms forced_end_le_free_end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
