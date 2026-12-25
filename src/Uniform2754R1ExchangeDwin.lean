import Mathlib.Data.Nat.Find
set_option autoImplicit false

/-! First-difference split for the detached game (checklist 2.2.5, R1Exchange: "define Dwin and
prove the finite first-difference inequality"). Abstract finite statement: a raw and a detached
run are sequences of states, `pay i` says that a priced event occurs at step `i`, and `win`
accepts a masked win. Pointwise, a raw win forces one of: a payment before the end, a first
difference of the two runs (with no payment and agreement before it), or full agreement through
acceptance with no payment. -/
namespace Uniform2754.R1Exchange

variable {σ : Type} (raw det : ℕ → σ) (pay : ℕ → Prop) (win : σ → Prop) (n : ℕ)

/-- The event `Dwin` for runs of length `n`. -/
def Dwin : Prop :=
  (∃ i, i < n ∧ pay i) ∨
  (∃ i, i ≤ n ∧ raw i ≠ det i ∧ (∀ j, j < i → raw j = det j) ∧ ∀ j, j < i → ¬ pay j) ∨
  ((∀ i, i ≤ n → raw i = det i) ∧ win (raw n) ∧ ∀ j, j < n → ¬ pay j)

/-- Pointwise: a win of the raw run lies in `Dwin`. -/
theorem win_dwin (h : win (raw n)) : Dwin raw det pay win n := by
  classical
  by_cases hp : ∃ i, i < n ∧ pay i
  · exact Or.inl hp
  · by_cases ha : ∀ i, i ≤ n → raw i = det i
    · exact Or.inr (Or.inr ⟨ha, h, fun j hj hpj => hp ⟨j, hj, hpj⟩⟩)
    · have hex : ∃ i, i ≤ n ∧ raw i ≠ det i := by
        by_contra hc
        exact ha (fun i hi => by
          by_contra hne
          exact hc ⟨i, hi, hne⟩)
      have hspec := Nat.find_spec hex
      refine Or.inr (Or.inl ⟨Nat.find hex, hspec.1, hspec.2, ?_, ?_⟩)
      · intro j hj
        by_contra hne
        exact Nat.find_min hex hj ⟨le_trans (le_of_lt hj) hspec.1, hne⟩
      · intro j hj hpj
        exact hp ⟨j, lt_of_lt_of_le hj hspec.1, hpj⟩

/-- The indicator form used for the bound `E L ≤ Pr[Dwin]`. -/
theorem win_le_dwin [Decidable (win (raw n))] [Decidable (Dwin raw det pay win n)] :
    (if win (raw n) then 1 else 0 : ℕ) ≤ (if Dwin raw det pay win n then 1 else 0 : ℕ) := by
  by_cases h : win (raw n)
  · simp [h, win_dwin raw det pay win n h]
  · simp [h]

end Uniform2754.R1Exchange
