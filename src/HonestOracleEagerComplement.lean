import HonestOracleEager

/-! The complement form of eager completeness, for
docs/reduction/Uniform2754WorkerThreeIssueLog.md §1 (1). The table law
`tableDraw D` never fails (`probFailure_tableDraw`, so total mass one as in
`tsum_probOutput_tableDraw`), so `1 - FAILURE ≤ Pr[All]` gives
`Pr[¬All] ≤ FAILURE`. The negation is outside the quantifier over messages. -/

namespace ShrincsGolf.Submission
open Alias29.Contest OracleComp OracleComp.EvalDist

/-- Total mass one: the event and its complement split it. -/
theorem tableDraw_all_add_not (D : Finset Query) (p : (D → BitVec 256) → Prop) :
    Pr[p | tableDraw D] + Pr[fun g => ¬p g | tableDraw D] = 1 := by
  simpa using probEvent_compl (tableDraw D) p

/-- Under completeness, on any finite table covering the every-message program,
the chance that some message fails is at most `FAILURE`. -/
theorem not_all_le_failure (s : Submission) (complete : s.Completeness)
    (sk : SecretKey) (D : Finset Query)
    (covers : footprint (liftM (s.everyMessageSucceeds sk) : OracleComp World Bool) ⊆ D) :
    Pr[fun g => ¬ ∀ m : Message,
      (evalWithAnswerFn (extend D ∅ g) (s.honest sk m)).success = true | tableDraw D]
        ≤ FAILURE :=
  probEvent_compl_le_of_one_sub_le (probFailure_tableDraw D)
    ((everyMessage_probability_eager s sk D covers) ▸ complete sk)

/-- Conversely the complement bound at every key and covering table gives
completeness, so the two forms are equivalent. -/
theorem completeness_iff_not_all_le (s : Submission) :
    s.Completeness ↔ ∀ (sk : SecretKey) (D : Finset Query),
      footprint (liftM (s.everyMessageSucceeds sk) : OracleComp World Bool) ⊆ D →
      Pr[fun g => ¬ ∀ m : Message,
        (evalWithAnswerFn (extend D ∅ g) (s.honest sk m)).success = true | tableDraw D]
          ≤ FAILURE := by
  refine ⟨fun c sk D h => not_all_le_failure s c sk D h, fun h sk => ?_⟩
  let D := footprint (liftM (s.everyMessageSucceeds sk) : OracleComp World Bool)
  rw [everyMessage_probability_eager s sk D (Finset.Subset.refl _)]
  exact probEvent_one_sub_le_of_compl_le (probFailure_tableDraw D)
    (h sk D (Finset.Subset.refl _))

end ShrincsGolf.Submission
