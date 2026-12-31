import Alias29ColumnContest
import ShrincsGolf.Statements
import EveryMessageUniv
import VCVio.EvalDist.Expectation
namespace Alias29.Contest
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
theorem fixed_liftM {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
  simulateQ (fixed h) (liftM p : OracleComp World α) = pure (evalWithAnswerFn h p) := by
 rw [← OracleComp.liftComp_eq_liftM,
  QueryImpl.simulateQ_liftComp_right_eq_of_apply (fixed h) (h.liftTarget ProbComp)
     (fun _ => rfl), simulateQ_liftTarget]
 rfl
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
theorem everyMessage_probability_eager (s : Submission) (sk : SecretKey)
  (D : Finset Query)
  (covers : footprint (liftM (s.everyMessageSucceeds sk) : OracleComp World Bool) ⊆ D) :
  Pr[= true | withRandomOracle (s.everyMessageSucceeds sk)] =
    Pr[fun g => ∀ m : Message,
      (evalWithAnswerFn (extend D ∅ g) (s.honest sk m)).success = true | tableDraw D] := by
 rw [evalSPMF_ext_iff.mp (withRandomOracle_eager _ D covers) true, probOutput_map]
 simp only [Submission.every_true_iff]
#print axioms everyMessage_probability_eager
end ShrincsGolf.Submission
