import Uniform2754LightMode

/-! UNTESTED. Narrow `modeMatrixN` facts. For `i = true` and `tag < 2` every quote vanishes, so
`modeMatrixN_true` gives `0`. For `i = false` the flag `seen` only matters when `out = false` and `tag < 2`:
`modeMatrixN_unseen` says the `seen = false` value is `0` in that case and equals the `seen = true` value
otherwise. Only the light mode file is imported. No `sorry`. -/
namespace Uniform2754.LightMode
open Alias29.PairLite

theorem modeQuoteN_true {u b : Nat} {n : Bool → Nat} {R T L : Nat} {seen a c r out : Bool}
    {tag : Nat} (ht : tag < 2) :
    modeQuoteN u b n R T L true seen a c r out tag = 0 := by
  have h3 : ¬ (3 = tag) := by omega
  have h2 : ¬ (2 = tag) := by omega
  simp [modeQuoteN, h3, h2]

theorem modeMatrixN_true (u b e l R T L : Nat) (seen out : Bool) (tag : Nat) (ht : tag < 2) :
    modeMatrixN u b e l R T L true seen out tag = 0 := by
  simp only [modeMatrixN]
  simp [modeQuoteN_true ht]

theorem modeQuoteN_unseen_zero {u b : Nat} {n : Bool → Nat} {R T L : Nat} {a c r : Bool}
    {tag : Nat} (ht : tag < 2) :
    modeQuoteN u b n R T L false false a c r false tag = 0 := by
  have h3 : ¬ (3 = tag) := by omega
  have h2 : ¬ (2 = tag) := by omega
  cases a <;> cases c <;> cases r <;> simp [modeQuoteN, h3, h2]

theorem modeQuoteN_seen {u b : Nat} {n : Bool → Nat} {R T L : Nat} {a c r out : Bool}
    {tag : Nat} (hcase : out = true ∨ 2 ≤ tag) :
    modeQuoteN u b n R T L false false a c r out tag =
      modeQuoteN u b n R T L false true a c r out tag := by
  rcases hcase with rfl | h
  · simp [modeQuoteN]
  · have h0 : ¬ (0 = tag) := by omega
    have h1 : ¬ (1 = tag) := by omega
    cases a <;> cases c <;> cases r <;> cases out <;> simp [modeQuoteN, h0, h1]

theorem modeMatrixN_unseen (u b e l R T L : Nat) (out : Bool) (tag : Nat) :
    modeMatrixN u b e l R T L false false out tag =
      if out = false ∧ tag < 2 then 0 else modeMatrixN u b e l R T L false true out tag := by
  by_cases h : out = false ∧ tag < 2
  · rw [if_pos h]
    obtain ⟨rfl, ht⟩ := h
    simp only [modeMatrixN]
    simp [modeQuoteN_unseen_zero ht]
  · rw [if_neg h]
    have hcase : out = true ∨ 2 ≤ tag := by
      by_cases ho : out = true
      · exact Or.inl ho
      · right
        have hf : out = false := by simpa using ho
        exact Nat.le_of_not_gt (fun ht => h ⟨hf, ht⟩)
    simp only [modeMatrixN]
    simp only [modeQuoteN_seen hcase]

#print axioms modeMatrixN_true
#print axioms modeMatrixN_unseen
end Uniform2754.LightMode
