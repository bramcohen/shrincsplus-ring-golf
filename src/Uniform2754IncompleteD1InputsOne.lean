import Uniform2754IncompleteD1Outer

/-! A Boolean form of `Packed.Inputs` with at most one term per count, for
checks by `decide +kernel`: `inputsOne_sound` turns `inputsOne … = true` into
the `Inputs` field of a cell check. A count with stored length 0 must have a
zero bill; length 1 stores one price index, quote and marker word. -/
namespace Uniform2754.D1.Packed
open Finset IncompleteRows
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option exponentiation.threshold 4096

def inputsOne (M : ℕ → ℚ≥0) (A : ℚ≥0) (q : ℕ) (F : ℕ → ℚ≥0) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n+1, a, r =>
    (decide (M (n+2) * A ≤ ((a%2^352:ℕ):ℚ≥0)) &&
      (if r%8 = 0 then decide (F (n+2) ≤ 0) else
        (decide (r%8 = 1) && decide (5 ≤ r/8%16) && decide (r/8%16 ≤ 9) &&
          decide (F (n+2) ≤ premium M q (n+2) (((r/8%16:ℕ):ℚ≥0)/1000) *
            ((r/8/16%2^192:ℕ):ℚ≥0) * ((r/8/2^196%2^224:ℕ):ℚ≥0))))) &&
    inputsOne M A q F n (a/2^352) (r/2^(3+420*(r%8)))

theorem inputsOne_sound {M : ℕ → ℚ≥0} {A : ℚ≥0} {q : ℕ} {F : ℕ → ℚ≥0} :
    ∀ {n a r : ℕ}, inputsOne M A q F n a r = true → Inputs M A q F n a r
  | 0, _, _, _ => trivial
  | n+1, a, r, h => by
    rw [inputsOne, Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨of_decide_eq_true h1, ?_, inputsOne_sound h3⟩
    by_cases e : r%8 = 0
    · rw [if_pos e] at h2
      rw [e, le_antisymm (of_decide_eq_true h2) zero_le]
      exact Terms.nil _
    · rw [if_neg e] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨⟨⟨e1, lo⟩, hi⟩, cost⟩ := h2
      rw [e1]
      have t := Terms.cons (M := M) (q := q) (c := n+2) lo hi cost (Terms.nil (r/8/2^420))
      rw [add_zero] at t
      exact t

end
end Uniform2754.D1.Packed
