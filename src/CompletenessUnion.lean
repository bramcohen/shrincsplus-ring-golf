import HonestOracleEager
import HonestSuccessIff

/-! A per-message bound for honest executions suffices for the all-message test.
The union bound is taken over a *single* finite random table. It requires no
independence between different messages, or between stages of an honest run. -/

namespace ShrincsGolf.Submission
open Alias29.Contest OracleComp OracleComp.EvalDist

theorem completeness_of_failure_sum (s : Submission)
    (bad : ∀ sk : SecretKey,
      ∑ m : Message, Pr[fun r => r.success = false | withRandomOracle (s.honest sk m)] ≤
        FAILURE) : s.Completeness := by
  classical
  intro sk
  let queries (m : Message) := footprint (liftM (s.honest sk m) : OracleComp World HonestResult)
  let D := footprint (liftM (s.everyMessageSucceeds sk) : OracleComp World Bool) ∪
    Finset.univ.biUnion queries
  have covers (m : Message) : queries m ⊆ D :=
    (Finset.subset_biUnion_of_mem queries (Finset.mem_univ m)).trans Finset.subset_union_right
  rw [s.everyMessage_probability_eager sk D Finset.subset_union_left]
  apply probEvent_one_sub_le_of_compl_le (probFailure_tableDraw D)
  let fail (m : Message) (g : D → BitVec 256) :=
    (evalWithAnswerFn (extend D ∅ g) (s.honest sk m)).success = false
  have union := probEvent_exists_finset_le_sum Finset.univ (tableDraw D) fail
  simp only [Finset.mem_univ, true_and] at union
  simp only [not_forall, Bool.not_eq_true]
  refine union.trans (le_trans ?_ (bad sk))
  apply Finset.sum_le_sum
  intro m _
  rw [← probEvent_evalSPMF (withRandomOracle (s.honest sk m)),
    withRandomOracle_eager _ D (covers m), probEvent_evalSPMF, probEvent_map]
  exact le_rfl

/-- Uniform version for tail estimates. The cardinality factor is paid only once. -/
theorem completeness_of_message_bound (s : Submission) (ε : ENNReal)
    (budget : (2 : ENNReal) ^ 256 * ε ≤ FAILURE)
    (bad : ∀ (sk : SecretKey) (m : Message),
      Pr[fun r => r.success = false | withRandomOracle (s.honest sk m)] ≤ ε) :
    s.Completeness := by
  apply s.completeness_of_failure_sum
  intro sk
  refine (Finset.sum_le_sum (fun m _ => bad sk m)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    show Fintype.card Message = 2 ^ 256 from Fintype.card_bitVec 256,
    Nat.cast_pow, Nat.cast_ofNat]
  exact budget

/-- The competition allows failure probability 2⁻¹²⁸ over all 2²⁵⁶ messages. -/
theorem completeness_of_message_tail (s : Submission)
    (bad : ∀ (sk : SecretKey) (m : Message),
      Pr[fun r => r.success = false | withRandomOracle (s.honest sk m)] ≤
        1 / (2 : ENNReal) ^ 384) : s.Completeness := by
  refine s.completeness_of_message_bound _ ?_ bad
  rw [← mul_div_assoc, show (384 : Nat) = 256 + 128 by rfl, pow_add,
    ENNReal.mul_div_mul_left _ _ (ENNReal.pow_ne_zero two_ne_zero 256)
      (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)]
  exact le_rfl

/-- If keygen always returns a key and the verifier accepts the signer's outputs,
only the probability of signing giving up remains to be bounded. -/
theorem completeness_of_sign_tail (s : Submission)
    (keygen : ∀ (h : Hash) (sk : SecretKey), ∃ pk,
      (evalWithAnswerFn h (s.run .keygen sk)).output = some pk)
    (verify_sign : ∀ (h : Hash) (sk : SecretKey) (m : Message) pk sig,
      (evalWithAnswerFn h (s.run .keygen sk)).output = some pk →
      (evalWithAnswerFn h (s.run .sign (sk, m))).output = some sig →
      (evalWithAnswerFn h (s.run .verify (m, pk, sig))).output.isSome = true)
    (giveup : ∀ (sk : SecretKey) (m : Message),
      Pr[fun r => r.output = none | withRandomOracle (s.run .sign (sk, m))] ≤
        1 / (2 : ENNReal) ^ 384) : s.Completeness := by
  classical
  apply s.completeness_of_message_tail
  intro sk m
  have failed (h : Hash) (hf : (evalWithAnswerFn h (s.honest sk m)).success = false) :
      (evalWithAnswerFn h (s.run .sign (sk, m))).output = none := by
    obtain ⟨pk, hk⟩ := keygen h sk
    cases hs : (evalWithAnswerFn h (s.run .sign (sk, m))).output with
    | none => rfl
    | some sig =>
      have ok := (s.honest_success_iff h sk m).mpr
        ⟨pk, sig, hk, hs, verify_sign h sk m pk sig hk hs⟩
      exact False.elim (Bool.false_ne_true (hf.symm.trans ok))
  let D := footprint (liftM (s.honest sk m) : OracleComp World HonestResult) ∪
    footprint (liftM (s.run .sign (sk, m)) : OracleComp World _)
  refine le_trans ?_ (giveup sk m)
  rw [← probEvent_evalSPMF (withRandomOracle (s.honest sk m)),
    ← probEvent_evalSPMF (withRandomOracle (s.run .sign (sk, m))),
    withRandomOracle_eager _ D Finset.subset_union_left,
    withRandomOracle_eager _ D Finset.subset_union_right,
    probEvent_evalSPMF, probEvent_evalSPMF, probEvent_map, probEvent_map]
  exact probEvent_mono fun g _ => failed (extend D ∅ g)

#print axioms completeness_of_failure_sum
#print axioms completeness_of_message_bound
#print axioms completeness_of_message_tail
#print axioms completeness_of_sign_tail
end ShrincsGolf.Submission
