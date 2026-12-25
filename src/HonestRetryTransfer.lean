import HonestRetryBound
import HonestSignCutoff

/-! Transfer a finite model to the hash table used by a direct program.
A bijection may split a padded table into side information and a uniform
sample. The side information can select a different initial state and
different transition probabilities. Reuse of a hash query does not by
itself supply a fresh sample. -/

open scoped BigOperators
open ShrincsGolf OracleComp

namespace Alias29.Contest

variable {X Pad Env Ω : Type} [Fintype X] [Fintype Pad] [Nonempty Pad]
  [Fintype Env] [Nonempty Env] [Fintype Ω]

theorem average_le_of_split (split : X × Pad ≃ Env × Ω) (f : X → ℝ) (g : Env → Ω → ℝ)
    {c : ℝ} (bound : ∀ x z, f x ≤ g (split (x,z)).1 (split (x,z)).2)
    (each : ∀ y, (𝔼 w, g y w) ≤ c) : (𝔼 x, f x) ≤ c := by
  have pad : (𝔼 x, f x) = 𝔼 p : X × Pad, f p.1 := by
    rw [← Finset.univ_product_univ, Finset.expect_product]
    simp
  let cost (p : Env × Ω) := g p.1 p.2
  rw [pad]
  calc
    _ ≤ 𝔼 p, cost (split p) := Finset.expect_le_expect fun p _ => bound p.1 p.2
    _ = 𝔼 p, cost p := Fintype.expect_equiv split _ _ (fun _ => rfl)
    _ ≤ c := by
      rw [← Finset.univ_product_univ, Finset.expect_product]
      exact (Finset.expect_le_expect (fun y _ => each y)).trans_eq (Fintype.expect_const c)

/-- A search bound over any finite uniform model can supply `CostBound.moment`.
The comparison is between counts before exponentiation. -/
theorem moment_of_split (budget : Nat) (split : X × Pad ≃ Env × Ω)
    (count : X → Nat) (model : Env → Ω → Nat)
    (bound : ∀ x z, count x ≤ model (split (x,z)).1 (split (x,z)).2)
    (each : ∀ y, (𝔼 w, blockRate budget ^ model y w) ≤ (2 : ℝ)^16) :
    (𝔼 x, blockRate budget ^ count x) ≤ (2 : ℝ)^16 :=
  average_le_of_split split _ (fun y w => blockRate budget ^ model y w)
    (fun x z => pow_le_pow_right₀ (blockRate_one _) (bound x z)) each

open Alias29.SignRetry

/-- Cast the uniform tape probability to the real average used by
`CostBound.earlyMass` without changing the event or its normalization. -/
theorem tape_average {S A : Type} [Fintype A] (visit : Visit S A) (n k : Nat) (s : S) :
    (𝔼 tape : Fin n → A, if exhausted visit n k s tape then (1 : ℝ) else 0) =
      (failure visit n k s : ℝ) := by
  rw [SignRetry.failure, Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp

namespace CostBound

/-- To pay for early failures, match the direct hash table to a fresh tape
and show that each failure below the cutoff outside the key event exhausts
that tape. No probability bound on the machine is assumed. -/
theorem earlyMass_le_of_retry {α S A : Type} [Fintype A] [Nonempty A]
    {p : OracleComp HashSpec (RunResult α)} (model : CostBound p BUDGET_SIGN)
    {lost : OracleComp HashSpec Bool} {form : RateForm}
    {fuel slots : Nat} (hn : 2^25 ≤ fuel) (hk : 26 ≤ slots)
    (split : ((model.queries → BitVec 256) × Pad) ≃ Env × (Fin fuel → A))
    (visit : Env → Visit S A) (start : Env → S) (safe : Env → S → Prop)
    (init : ∀ y, safe y (start y))
    (rates : ∀ y, Valid (visit y) (safe y) fuel slots form)
    (cover : ∀ g z, model.EarlyFailure lost g →
      let p := split (g,z)
      exhausted (visit p.1) fuel slots (start p.1) p.2 = true) :
    model.earlyMass lost ≤ 1 / (2 : ℝ)^389 := by
  classical
  unfold earlyMass
  apply average_le_of_split split _
    (fun y tape => if exhausted (visit y) fuel slots (start y) tape then 1 else 0)
  · intro g z
    by_cases bad : model.EarlyFailure lost g
    · simp [bad, cover g z bad]
    · simp [bad]; split <;> norm_num
  · intro y
    rw [tape_average]
    have h := (Rat.cast_le (K := ℝ)).mpr (failure_tail (rates y) hn hk (start y) (init y))
    push_cast at h
    exact h

end CostBound
#print axioms average_le_of_split
#print axioms moment_of_split
#print axioms tape_average
#print axioms CostBound.earlyMass_le_of_retry
end Alias29.Contest
