import KeygenAdaptiveMoment
import SignAverageMoment
import Images2752

/-! Section 3.3. Charge the signer alone, starting with the answers learned
by keygen. The two adaptive recurrences are exact even when keygen fails.
The remaining inequalities concern one secret key at a time. -/

open ShrincsGolf OracleComp OracleComp.EvalDist
open scoped BigOperators
set_option autoImplicit false
noncomputable section

namespace Alias29.Contest.Adaptive

variable {α : Type}

/-- At unit rate, only the return value contributes to the average. -/
theorem value (p : OracleComp HashSpec α) (w : α → ℝ) (c : RCache) :
    price 1 p (fun a _ => w a) c =
      let D := footprint (liftM p : OracleComp World α)
      𝔼 g, w (evalWithAnswerFn (extend D c g) p) := by
  simpa using table_weight 1 p _ (Finset.Subset.refl _) c w

theorem value_const (p : OracleComp HashSpec α) (w : ℝ) (c : RCache) :
    price 1 p (fun _ _ => w) c = w := by
  rw [value p (fun _ => w)]
  simp

theorem value_nonneg (p : OracleComp HashSpec α) (w : α → ℝ)
    (hw : ∀ x, 0 ≤ w x) (c : RCache) :
    0 ≤ price 1 p (fun a _ => w a) c := by
  rw [value]
  exact Finset.expect_nonneg (fun _ _ => hw _)

theorem value_oracle (p : OracleComp HashSpec α) (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) :
    expectedValue (withRandomOracle p) (fun x => ENNReal.ofReal (w x)) =
      ENNReal.ofReal (price 1 p (fun x _ => w x) ∅) := by
  rw [expectedValue_congr (evalSPMF_ext_iff.mp
    (withRandomOracle_eager p _ (Finset.Subset.refl _))), expectedValue_map,
    table_average _ _ (fun _ => hw _), value]

/-- The returned block count agrees with the query-by-query charge for
any initial cache, including a cache filled by an earlier machine run. -/
theorem charge (r : ℝ) (s : Submission) (p : Program) (i : ShrincsGolf.Input s.sizes p) (c : RCache) :
    price 1 (s.run p i) (fun a _ => r ^ a.compressions) c =
      price r (s.run p i) (fun _ _ => 1) c := by
  rw [value (s.run p i) (fun a => r ^ a.compressions),
    table r (s.run p i) _ (Finset.Subset.refl _)]
  simp only [s.run_compressions_eq_calls_add, compBlocks_eq_calls_add]

end Alias29.Contest.Adaptive

namespace ShrincsGolf.Submission
open Alias29.Contest

/-- Keygen is run at rate one. A failed keygen skips signing, so its
terminal weight is one. Otherwise the signer inherits the same cache. -/
def signPrice (s : Submission) (sk : SecretKey) (m : Message) : ℝ :=
  Adaptive.price 1 (s.run .keygen sk) (fun k c =>
    match k.output with
    | none => 1
    | some _ => Adaptive.price (blockRate BUDGET_SIGN)
        (s.run .sign (sk, m)) (fun _ _ => 1) c) ∅

/-- Verification cannot change the signing charge, even on rejection. -/
theorem signPrice_eq (s : Submission) (sk : SecretKey) (m : Message) :
    Adaptive.price 1 (s.honest sk m)
      (fun a _ => blockRate BUDGET_SIGN ^ a.compressions .sign) ∅ =
      s.signPrice sk m := by
  unfold honest signPrice
  rw [Adaptive.bind]
  congr 1
  funext k c
  cases hk : k.output with
  | none => simp [Adaptive.done]
  | some pk =>
    simp only [Adaptive.bind]
    rw [← Adaptive.charge (blockRate BUDGET_SIGN) s .sign (sk, m) c]
    congr 1
    funext a cache
    cases hs : a.output with
    | none => simp [Adaptive.done]
    | some sig =>
      simp only [Adaptive.bind]
      exact Adaptive.value_const (s.run .verify (m, pk, sig))
        (blockRate BUDGET_SIGN ^ a.compressions) cache

/-- Average once over messages at the fixed key, with the initial cache empty. -/
theorem signMoment_adaptive (s : Submission) (sk : SecretKey) :
    s.budgetMoment sk .sign BUDGET_SIGN = ENNReal.ofReal (𝔼 m, s.signPrice sk m) := by
  let weight := fun a : HonestResult => blockRate BUDGET_SIGN ^ a.compressions .sign
  have hw : ∀ a, 0 ≤ weight a :=
    fun _ => pow_nonneg (zero_le_one.trans (blockRate_one _)) _
  rw [budgetMoment, expectedValue_bind]
  change expectedValue ($ᵗ Message : ProbComp Message) (fun m =>
    expectedValue (withRandomOracle (s.honest sk m))
      (fun r => blockPrice BUDGET_SIGN (r.compressions .sign))) = _
  have eq (m : Message) :
      expectedValue (withRandomOracle (s.honest sk m))
        (fun r => blockPrice BUDGET_SIGN (r.compressions .sign)) =
        ENNReal.ofReal (s.signPrice sk m) := by
    rw [← signPrice_eq]
    simp_rw [blockPrice_eq]
    exact Adaptive.value_oracle (s.honest sk m) weight hw
  simp_rw [eq]
  apply message_average
  intro m
  rw [← signPrice_eq]
  exact Adaptive.value_nonneg (s.honest sk m) weight hw _

/-- Keygen is charged independently of whether a public key was returned. -/
theorem keygenMoment_adaptive (s : Submission) (sk : SecretKey) :
    s.budgetMoment sk .keygen BUDGET_KEYGEN =
      ENNReal.ofReal (Adaptive.price (blockRate BUDGET_KEYGEN)
        (s.run .keygen sk) (fun _ _ => 1) ∅) := by
  rw [keygenMoment_eq_direct]
  simp_rw [blockPrice_eq]
  rw [← Adaptive.charge (blockRate BUDGET_KEYGEN) s .keygen sk]
  exact Adaptive.value_oracle (s.run .keygen sk)
    (fun a => blockRate BUDGET_KEYGEN ^ a.compressions)
    (fun _ => pow_nonneg (zero_le_one.trans (blockRate_one _)) _)

#print axioms signPrice_eq
#print axioms signMoment_adaptive
#print axioms keygenMoment_adaptive
end ShrincsGolf.Submission

namespace Alias29.U2752
open Alias29.Contest

/-- Both prices are for the exported images. No correctness, termination
or total-keygen premise is required for this reduction. -/
theorem images2752_compressionBudgets_iff :
    images2752.CompressionBudgets ↔
      (∀ sk : SecretKey, Adaptive.price (blockRate BUDGET_KEYGEN)
        (images2752.run .keygen sk) (fun _ _ => 1) ∅ ≤ (2 : ℝ)^16) ∧
      (∀ sk : SecretKey, (𝔼 m, images2752.signPrice sk m) ≤ (2 : ℝ)^16) := by
  rw [Submission.compressionBudgets_iff]
  simp only [Submission.keygenMoment_adaptive, Submission.signMoment_adaptive, price_le_iff]

#print axioms images2752_compressionBudgets_iff
end Alias29.U2752
