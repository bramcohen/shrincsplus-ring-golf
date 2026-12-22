import Uniform2754LightActiveSplits

/-! UNTESTED. Membership in `activeSplits T m` by the exact index range, the nonzero test and the value, and duplicate freedom of its indices. -/
namespace Uniform2754.LightPriceDigits

/-- UNTESTED. An entry is returned by `activeSplits T m` exactly when its index is below `m`, its count is nonzero and its value is the count. -/
theorem mem_activeSplits (T : Nat → Nat) (m j v : Nat) :
    (j, v) ∈ activeSplits T m ↔ j < m ∧ T j ≠ 0 ∧ v = T j := by
  induction m with
  | zero => simp [activeSplits]
  | succ m ih =>
    by_cases h : T m = 0
    · have e : activeSplits T (m+1) = activeSplits T m := by simp [activeSplits, h]
      rw [e, ih]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨by omega, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩
        have hj : j ≠ m := by
          intro e'
          subst e'
          exact h2 h
        exact ⟨by omega, h2, h3⟩
    · have e : activeSplits T (m+1) = (m, T m) :: activeSplits T m := by simp [activeSplits, h]
      rw [e, List.mem_cons, ih]
      constructor
      · rintro (h1 | ⟨h1, h2, h3⟩)
        · simp only [Prod.mk.injEq] at h1
          obtain ⟨h1, h2⟩ := h1
          subst h1
          exact ⟨by omega, h, h2⟩
        · exact ⟨by omega, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩
        by_cases hj : j = m
        · subst hj
          exact Or.inl (by simp [h3])
        · exact Or.inr ⟨by omega, h2, h3⟩

/-- UNTESTED. Every index returned by `activeSplits T m` is below `m`. -/
theorem activeSplits_index_lt (T : Nat → Nat) (m : Nat) (l : Nat × Nat) (hl : l ∈ activeSplits T m) : l.1 < m := by
  obtain ⟨j, v⟩ := l
  exact ((mem_activeSplits T m j v).1 hl).1

/-- UNTESTED. The indices returned by `activeSplits T m` are duplicate free, so no entry is charged twice in `splitDot` tables. -/
theorem activeSplits_nodup (T : Nat → Nat) (m : Nat) : ((activeSplits T m).map Prod.fst).Nodup := by
  induction m with
  | zero => simp [activeSplits]
  | succ m ih =>
    by_cases h : T m = 0
    · have e : activeSplits T (m+1) = activeSplits T m := by simp [activeSplits, h]
      rw [e]
      exact ih
    · have e : activeSplits T (m+1) = (m, T m) :: activeSplits T m := by simp [activeSplits, h]
      rw [e, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih⟩
      intro hm
      obtain ⟨l, hl, hl1⟩ := List.mem_map.1 hm
      have := activeSplits_index_lt T m l hl
      omega

#print axioms mem_activeSplits
#print axioms activeSplits_nodup
end Uniform2754.LightPriceDigits
