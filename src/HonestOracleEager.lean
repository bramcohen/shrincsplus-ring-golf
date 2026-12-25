import Alias29ColumnContest
import CompressionBudgetCases
import EveryMessageUniv
import VCVio.EvalDist.Expectation

/-! Transfer the honest experiments to finite tables. The query type has no length bound,
so we sample only the footprint of the program, including all possible continuations.
The every-message test runs under one table shared by all messages. -/

namespace Alias29.Contest
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist

/-- Lifting a hash-only computation into the shared world uses no private coins. -/
theorem fixed_liftM {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    simulateQ (fixed h) (liftM p : OracleComp World α) = pure (evalWithAnswerFn h p) := by
  rw [← OracleComp.liftComp_eq_liftM,
    QueryImpl.simulateQ_liftComp_right_eq_of_apply (fixed h) (h.liftTarget ProbComp)
      (fun _ => rfl), simulateQ_liftTarget]
  rfl

/-- Any finite superset of the reachable hash queries can be used. In particular, the
footprint itself always works, without a finiteness assumption on the query type. -/
theorem withRandomOracle_eager {α : Type} (p : OracleComp HashSpec α) (D : Finset Query)
    (covers : footprint (liftM p : OracleComp World α) ⊆ D) :
    𝒮[withRandomOracle p] =
      𝒮[(fun g => evalWithAnswerFn (extend D ∅ g) p) <$> tableDraw D] := by
  have routed : simulateQ shared (liftM p : OracleComp World α) =
      simulateQ HashSpec.randomOracle p :=
    QueryImpl.simulateQ_add_liftM_right (unifFwdImpl HashSpec) HashSpec.randomOracle p
  rw [withRandomOracle, ← routed, shared_eager _ D covers, map_eq_pure_bind]
  exact evalSPMF_bind_congr' _ fun g => by rw [fixed_liftM]

#print axioms fixed_liftM
#print axioms withRandomOracle_eager
end Alias29.Contest

namespace ShrincsGolf.Submission
open Alias29.Contest OracleComp OracleComp.EvalDist

/-- Exact success probability, so lower bounds transfer in the completeness direction.
The table draw is outside the quantifier over messages. -/
theorem everyMessage_probability_eager (s : Submission) (sk : SecretKey)
    (D : Finset Query)
    (covers : footprint (liftM (s.everyMessageSucceeds sk) : OracleComp World Bool) ⊆ D) :
    Pr[= true | withRandomOracle (s.everyMessageSucceeds sk)] =
      Pr[fun g => ∀ m : Message,
        (evalWithAnswerFn (extend D ∅ g) (s.honest sk m)).success = true | tableDraw D] := by
  rw [evalSPMF_ext_iff.mp (withRandomOracle_eager _ D covers) true, probOutput_map]
  simp only [Submission.every_true_iff]

/-- Completeness with no outstanding footprint condition. -/
theorem completeness_iff_eager (s : Submission) :
    s.Completeness ↔ ∀ sk : SecretKey,
      let D := footprint (liftM (s.everyMessageSucceeds sk) : OracleComp World Bool)
      1 - FAILURE ≤ Pr[fun g => ∀ m : Message,
        (evalWithAnswerFn (extend D ∅ g) (s.honest sk m)).success = true | tableDraw D] := by
  unfold Submission.Completeness
  apply forall_congr'
  intro sk
  rw [everyMessage_probability_eager s sk _ (Finset.Subset.refl _)]

/-- The compression moment first samples a message. For each message the table covers
the entire honest run, so keygen, sign and verify see consistent answers. -/
theorem budgetMoment_eager (s : Submission) (sk : SecretKey) (program : Program) (budget : Nat) :
    s.budgetMoment sk program budget =
      expectedValue ($ᵗ Message : ProbComp Message) fun m =>
        let D := footprint (liftM (s.honest sk m) : OracleComp World HonestResult)
        expectedValue (tableDraw D) fun g =>
          let result := evalWithAnswerFn (extend D ∅ g) (s.honest sk m)
          (2 : ENNReal) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) *
            (result.compressions program : ℝ) / budget) := by
  rw [budgetMoment, expectedValue_bind]
  apply congrArg (expectedValue ($ᵗ Message : ProbComp Message))
  funext m
  rw [expectedValue_congr (evalSPMF_ext_iff.mp
    (withRandomOracle_eager (s.honest sk m) _ (Finset.Subset.refl _))), expectedValue_map]

#print axioms everyMessage_probability_eager
#print axioms completeness_iff_eager
#print axioms budgetMoment_eager
end ShrincsGolf.Submission
