import Uniform2754ChainLateProofDpBits

/-! Accumulate the dated indicators. The oldest bit is read only when
the terminal date is at the start of a block. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
namespace CensusDp

def base (j : ℕ) := j / 4 * 4
def startDate (j : ℕ) := base j - (if j % 4 < 2 then 12 else 8)

def record (j : ℕ) (extra active : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t+1 => stepFlags (startDate j) (base j) t 0 (record j extra active t) (extra t) (active t)

variable {j : ℕ} {extra active : ℕ → Bool}

theorem record_bit (i u : ℕ) :
    (record j extra active u).testBit i = true ↔
    ∃ t, t < u ∧ startDate j ≤ t ∧ (extra t ∨ base j ≤ t ∧ active t) ∧
      blockBit (base j) t = i := by
  induction u with
  | zero => simp [record]
  | succ u ih =>
    rw [record,step_bit,ih]
    simp only [ne_eq,not_true_eq_false,false_or]
    constructor
    · rintro (⟨t,lt,lo,e,h⟩ | ⟨⟨lo,e⟩,h⟩)
      · exact ⟨t,by omega,lo,e,h⟩
      · exact ⟨u,by omega,lo,e,h⟩
    · rintro ⟨t,lt,lo,e,h⟩
      by_cases eq : t = u
      · subst t
        exact .inr ⟨⟨lo,e⟩,h⟩
      exact .inl ⟨t,by omega,lo,e,h⟩

theorem older_bit (long : 12 ≤ j) {i : ℕ} (hi : i < 3) (read : i = 0 → j%4 = 0) :
    (record j extra active (j+1)).testBit i = true ↔
    ∃ t, base j - (12-4*i) ≤ t ∧ t < base j - (12-4*i) + 4 ∧ extra t := by
  rw [record_bit]
  unfold startDate blockBit base
  constructor
  · rintro ⟨t,lt,lo,e,h⟩
    exact ⟨t,by split at lo <;> omega,by omega,e.resolve_right (fun a => by omega)⟩
  · rintro ⟨t,lo,hi,e⟩
    exact ⟨t,by omega,by split <;> omega,.inl e,by omega⟩

theorem current_bit (sub : ∀ t, extra t → active t) :
    (record j extra active (j+1)).testBit 3 = true ↔
    ∃ t, base j ≤ t ∧ t < j+1 ∧ active t := by
  rw [record_bit]
  unfold startDate blockBit base
  constructor
  · rintro ⟨t,lt,lo,e,h⟩
    exact ⟨t,by omega,lt,e.elim (sub t) And.right⟩
  · rintro ⟨t,lo,hi,e⟩
    exact ⟨t,hi,by omega,.inr ⟨lo,e⟩,by omega⟩

#print axioms older_bit
#print axioms current_bit
end CensusDp
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
