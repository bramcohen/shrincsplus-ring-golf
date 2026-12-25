import HonestCostTransfer
import Uniform2754CompletenessLostKeyRun
import Uniform2754CompletenessTails
import Alias29Cycles

/-! The sign moment also pays for a cost cutoff. Charge the uncut
computation so an early exit cannot hide the cost that caused the exit.
The shared key failure is counted once. Only failures outside that event
are charged to the per-message tail. -/

open OracleComp OracleComp.EvalDist ShrincsGolf
open scoped BigOperators

namespace Alias29.Contest
open Alias29.Cycles (cutoff)

theorem cutoff_price : blockRate BUDGET_SIGN ^ cutoff = (2 : ℝ) ^ 404 := by
  rw [blockRate, ← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_natCast]
  congr 1
  norm_num [BUDGET_SIGN, cutoff]

/-- Markov at the public signing cutoff, including equality. -/
theorem cutoff_mass {Ω : Type} [Fintype Ω] (count : Ω → Nat)
    (moment : (𝔼 g, blockRate BUDGET_SIGN ^ count g) ≤ (2 : ℝ) ^ 16) :
    (𝔼 g, if cutoff ≤ count g then (1 : ℝ) else 0) ≤ 1 / 2^388 := by
  have h : (𝔼 g, if cutoff ≤ count g then (1 : ℝ) else 0) *
      blockRate BUDGET_SIGN ^ cutoff ≤ (2 : ℝ) ^ 16 := by
    rw [Finset.expect_mul]
    refine (Finset.expect_le_expect ?_).trans moment
    intro g _
    split
    · rename_i paid
      rw [one_mul]
      exact pow_le_pow_right₀ (blockRate_one _) paid
    · rw [zero_mul]
      exact pow_nonneg (zero_le_one.trans (blockRate_one _)) _
  rw [cutoff_price] at h
  apply (le_div_iff₀ (by positivity)).mpr
  apply (mul_le_mul_iff_left₀ (show (0 : ℝ) < 2^16 by positivity)).mp
  rw [mul_assoc, ← pow_add, one_mul]
  exact h

namespace CostBound
variable {α : Type} {p : OracleComp HashSpec (RunResult α)}
    (model : CostBound p BUDGET_SIGN)

variable (lost : OracleComp HashSpec Bool)

/-- Evaluate the key event and the sign run on one oracle. -/
noncomputable def joint (lost : OracleComp HashSpec Bool)
    (p : OracleComp HashSpec (RunResult α)) : OracleComp HashSpec (Bool × RunResult α) := do
  let l ← lost
  let r ← p
  pure (l, r)

/-- Outside the shared key event every reason for returning no output
below the cutoff must be covered, including faults and exhausted fuel. -/
def EarlyFailure (g : model.queries → BitVec 256) : Prop :=
  let h := extend model.queries ∅ g
  model.count g < cutoff ∧ evalWithAnswerFn h lost = false ∧ (evalWithAnswerFn h p).output = none

open scoped Classical in
noncomputable def earlyMass : ℝ :=
  𝔼 g, if model.EarlyFailure lost g then (1 : ℝ) else 0

theorem giveup_le (covers : footprint (liftM (joint lost p) : OracleComp World _) ⊆ model.queries) :
    Pr[fun r => r.1 = false ∧ r.2.output = none | withRandomOracle (joint lost p)] ≤
      ENNReal.ofReal (1 / (2 : ℝ)^388 + model.earlyMass lost) := by
  classical
  rw [← probEvent_evalSPMF (withRandomOracle (joint lost p)),
    withRandomOracle_eager _ model.queries covers, probEvent_evalSPMF, probEvent_map,
    table_probability]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ (add_le_add_left (cutoff_mass model.count model.moment) (model.earlyMass lost))
  rw [earlyMass, ← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro g _
  simp only [joint, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  by_cases h : cutoff ≤ model.count g
  · simp [h, EarlyFailure, Nat.not_lt.mpr h]
    split <;> norm_num
  · simp [h, EarlyFailure, Nat.lt_of_not_ge h]

theorem sign_tail (covers : footprint (liftM (joint lost p) : OracleComp World _) ⊆ model.queries)
    (early : model.earlyMass lost ≤ 1 / (2 : ℝ)^389) :
    Pr[fun r => r.1 = false ∧ r.2.output = none | withRandomOracle (joint lost p)] ≤
      1 / (2 : ENNReal)^389 + 1 / 2^388 := by
  refine (model.giveup_le lost covers).trans ?_
  refine (ENNReal.ofReal_le_ofReal (add_le_add_right early _)).trans ?_
  rw [add_comm, ENNReal.ofReal_add (by positivity) (by positivity)]
  simp [ENNReal.ofReal_pow]

end CostBound
#print axioms cutoff_price
#print axioms cutoff_mass
#print axioms CostBound.giveup_le
#print axioms CostBound.sign_tail
end Alias29.Contest

namespace ShrincsGolf.Submission
open Alias29.Contest

/-- A single set of cost witnesses suffices for the two honest fields.
The signer's moment is used both for pricing and to bound cutoff failures. -/
theorem honest_fields (s : Submission)
    (kg : ∀ sk : SecretKey, CostBound (s.run .keygen sk) BUDGET_KEYGEN)
    (sign : ∀ (sk : SecretKey) (m : Message), CostBound (s.run .sign (sk, m)) BUDGET_SIGN)
    (keygen : ∀ (h : Hash) (sk : SecretKey), ∃ pk,
      (evalWithAnswerFn h (s.run .keygen sk)).output = some pk)
    (verify_sign : ∀ (h : Hash) (sk : SecretKey) (m : Message) pk sig,
      (evalWithAnswerFn h (s.run .keygen sk)).output = some pk →
      (evalWithAnswerFn h (s.run .sign (sk, m))).output = some sig →
      (evalWithAnswerFn h (s.run .verify (m, pk, sig))).output.isSome = true)
    (lost : SecretKey → OracleComp HashSpec Bool) (eK : ENNReal) (hK : eK ≤ 28 / 2^133)
    (key : ∀ sk, Pr[fun b => b = true | withRandomOracle (lost sk)] ≤ eK)
    (covers : ∀ sk m, footprint (liftM (CostBound.joint (lost sk) (s.run .sign (sk, m))) :
      OracleComp World _) ⊆ (sign sk m).queries)
    (early : ∀ sk m, (sign sk m).earlyMass (lost sk) ≤ 1 / (2 : ℝ)^389) :
    s.Completeness ∧ s.CompressionBudgets := by
  exact ⟨s.completeness_of_lost_key_run lost eK _ keygen verify_sign key
    (fun sk m => (sign sk m).sign_tail (lost sk) (covers sk m) (early sk m)) (budget_numbers hK),
    s.compressionBudgets_of_costBounds kg sign⟩

#print axioms honest_fields
end ShrincsGolf.Submission
