import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Basic
set_option autoImplicit false
/-! The count screen on digit words: at most `bound` positions of a word sit at their local top
digit. This is the definition only. The word is `d : ℕ → ℕ` read at positions below `size`, and the
local top digit of position `c` is `top c` (the width of the position less one). The screened route
takes `bound = 2` and keeps the legacy count `v.count (htW l - 1) ≤ 2` as the case of a constant
`top`. No numeric table and no scan constant appears here: size, top, bound and the word are
parameters. -/
namespace Uniform2752.Screen
open Finset

/-- The positions of `d` below `size` that sit at their local top digit. -/
def tops (size : ℕ) (top d : ℕ → ℕ) : Finset ℕ :=
  (range size).filter fun c => d c = top c

/-- The screen: at most `bound` positions at their local top digit. -/
def Screened (bound size : ℕ) (top d : ℕ → ℕ) : Prop :=
  (tops size top d).card ≤ bound

instance (bound size : ℕ) (top d : ℕ → ℕ) : Decidable (Screened bound size top d) :=
  inferInstanceAs (Decidable ((tops size top d).card ≤ bound))

theorem mem_tops {size : ℕ} {top d : ℕ → ℕ} {c : ℕ} :
    c ∈ tops size top d ↔ c < size ∧ d c = top c := by
  unfold tops
  rw [mem_filter, mem_range]

theorem Screened.mono {a b size : ℕ} {top d : ℕ → ℕ} (h : Screened a size top d) (hab : a ≤ b) :
    Screened b size top d :=
  Nat.le_trans h hab

/-- A word with no position at its top digit passes every screen. -/
theorem screened_of_no_tops {bound size : ℕ} {top d : ℕ → ℕ}
    (h : ∀ c < size, d c ≠ top c) : Screened bound size top d := by
  have : tops size top d = ∅ := by
    ext c
    rw [mem_tops]
    constructor
    · rintro ⟨hc, e⟩
      exact absurd e (h c hc)
    · intro hc
      exact absurd hc (notMem_empty c)
  unfold Screened
  rw [this]
  exact Nat.zero_le _

/-- Dropping the last position can only lower the count of tops. -/
theorem tops_succ_subset (size : ℕ) (top d : ℕ → ℕ) :
    tops size top d ⊆ tops (size + 1) top d := by
  intro c hc
  rw [mem_tops] at hc ⊢
  exact ⟨Nat.lt_succ_of_lt hc.1, hc.2⟩

theorem Screened.of_succ {bound size : ℕ} {top d : ℕ → ℕ}
    (h : Screened bound (size + 1) top d) : Screened bound size top d :=
  Nat.le_trans (card_le_card (tops_succ_subset size top d)) h

#print axioms mem_tops
#print axioms Screened.mono
#print axioms screened_of_no_tops
#print axioms tops_succ_subset
#print axioms Screened.of_succ
end Uniform2752.Screen
