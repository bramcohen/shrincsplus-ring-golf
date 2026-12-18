import Uniform2754HighSourceOrderedStep
/-!
The true 4-day expectation against the model value (amine-s1).  DRAFT, UNTESTED (not built).  No `sorry`.

`trueExp_le` : by `ET_le_super` with `V n h = vrec n (4 - n) (stat h) (pre h)`; `oneStep` is the supersolution step for the four real days, and steps beyond the fourth have weight 0.
`ET` here is the recursive `n`-step expectation of `OrderedMarkov`: `ET T g (n + 1) h = ∑ h', T n h h' * ET T g n h'`, so the step used when `n` days remain is the one of day `3 - n`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace OrderedChain
open Finset
noncomputable section

/-- The step weights of `ET`: day `3 - n` when `n < 4` days remain, nothing after the fourth. -/
def trueT {H : Type} [Fintype H] (st : TrueStep H) (n : ℕ) (h h' : H) : ℚ :=
  if hn : n < 4 then st.T ⟨3 - n, by omega⟩ h h' else 0

theorem trueT_nonneg {H : Type} [Fintype H] (st : TrueStep H) (n : ℕ) (h h' : H) : 0 ≤ trueT st n h h' := by
  unfold trueT
  split_ifs
  · exact st.nonneg _ _ _
  · exact le_rfl

/-- **The true expectation is at most the model value.** -/
theorem trueExp_le {H : Type} [Fintype H] (st : TrueStep H) {R : Rows} (hR : R.Good) {pat : Pat}
    (hb : TrueStepBounds st R pat) (g : Res → St → ℚ) (g0 : ∀ p s, 0 ≤ g p s)
    (gm : ∀ s p p', p ≤ p' → g p s ≤ g p' s) (h : H) :
    ET (trueT st) (fun h => g (st.pre h) (st.stat h)) 4 h ≤ vrec R pat g 4 0 (st.stat h) (st.pre h) := by
  have key := ET_le_super (trueT st) (trueT_nonneg st) (fun h => g (st.pre h) (st.stat h))
    (fun n h => vrec R pat g n (4 - n) (st.stat h) (st.pre h)) (fun h => le_rfl) (by
      intro n h
      by_cases hn : n < 4
      · have h1 := oneStep st hR hb g g0 gm ⟨3 - n, by omega⟩ n h
        have e1 : 4 - n = (3 - n) + 1 := by omega
        have e2 : 4 - (n + 1) = 3 - n := by omega
        simp only [trueT, dif_pos hn, e1, e2]
        exact h1
      · simp only [trueT, dif_neg hn, zero_mul, Finset.sum_const_zero]
        exact vrec_nonneg hR pat g g0 _ _ _ _) 4 h
  simpa using key

#print axioms trueExp_le
end
end OrderedChain
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
