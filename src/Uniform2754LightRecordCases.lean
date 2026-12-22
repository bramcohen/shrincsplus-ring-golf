import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.NormNum

/-! UNTESTED. Case glue for the record bridge: the first-payment bound (ticket 0), the interior bounds (tickets 1..6)
and the root bound (ticket 7) assemble into the single bound `T i p <= recordBound x i p` for every p < 8, with
`recordBound x i p = x_i,p.1 / x_i,p.2 * stepOf p`.  No `sorry`. -/
namespace Uniform2754.LightRecordCases

def stepOf (p : ℕ) : ℚ :=
  if p = 0 then 1 else 4000 / 3999 * (1000 / 999) ^ (if p = 7 then 6 else p - 1)

def recordBound (x : Fin 3 → ℕ → ℕ × ℕ) (i : Fin 3) (p : ℕ) : ℚ :=
  ((x i p).1 : ℚ) / (x i p).2 * stepOf p

theorem bound_of_cases (T : Fin 3 → ℕ → ℚ) (x : Fin 3 → ℕ → ℕ × ℕ)
    (h0 : ∀ i, T i 0 ≤ ((x i 0).1 : ℚ) / (x i 0).2)
    (hint : ∀ i, ∀ a, 1 ≤ a → a ≤ 6 →
      T i a ≤ ((x i a).1 : ℚ) / (x i a).2 * (4000 / 3999 * (1000 / 999) ^ (a - 1)))
    (h7 : ∀ i, T i 7 ≤ ((x i 7).1 : ℚ) / (x i 7).2 * (4000 / 3999 * (1000 / 999) ^ 6)) :
    ∀ i, ∀ p < 8, T i p ≤ recordBound x i p := by
  intro i p hp
  unfold recordBound stepOf
  by_cases a : p = 0
  · subst a; simpa using h0 i
  by_cases b : p = 7
  · subst b; simpa using h7 i
  rw [if_neg a, if_neg b]
  exact hint i p (by omega) (by omega)

#print axioms bound_of_cases
end Uniform2754.LightRecordCases
