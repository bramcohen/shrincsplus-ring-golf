import CandidateKeygenReadback
import SignPlanOutput
import SignRunResult
import HonestSuccessReadback
import HonestFailSign

/-! UNTESTED. `HonestSuccessReadback` for the candidate with the proven keygen output substituted:
the honest experiment succeeds exactly when the sign run exits successfully with some signature
that, read back with the keygen plan's public key, makes the direct verify exit successfully. With
`SignPremises`, one step witness ties the sign run to its plan: the none outcome fails the
experiment with the keygen and sign charges kept, and a plan signature `s` makes the experiment
succeed exactly when verify on `(msg, keygen key, s)` exits successfully. The layout fact
`candidate.layout.publicKey = 32` stays an explicit premise. -/

namespace Alias29.Images.Tree
open ShrincsGolf ShrincsGolf.Riscv OracleComp
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Scheme Startup
open FieldTree.Sr

set_option maxHeartbeats 800000 in
theorem candidate_honest_success_iff (hl : candidate.layout.publicKey = 32) (sk : SecretKey)
    (msg : Message) (oracle : Hash) :
    (evalWithAnswerFn oracle (candidate.honest sk msg)).success = true ↔
      ∃ sig : Bytes candidate.sizes.signature,
        ((candidate.exec oracle .sign (sk, msg)).exit = .success ∧
          Riscv.readBuffer (candidate.exec oracle .sign (sk, msg)).state
            candidate.layout.signature candidate.sizes.signature = sig) ∧
        (candidate.exec oracle .verify
          (msg, evalWithAnswerFn oracle (Pk.kgPlan (publicTree sk)), sig)).exit = .success := by
  rw [Submission.honest_success_iff_readback]
  have hk := candidate_keygen_readback hl sk oracle
  constructor
  · rintro ⟨pk, sig, ⟨_, hpk⟩, hs, hv⟩
    rw [hl] at hpk
    have hpk' : pk = evalWithAnswerFn oracle (Pk.kgPlan (publicTree sk)) := hpk.symm.trans hk.2
    refine ⟨sig, hs, ?_⟩
    rw [← hpk']
    exact hv
  · rintro ⟨sig, hs, hv⟩
    exact ⟨evalWithAnswerFn oracle (Pk.kgPlan (publicTree sk)), sig,
      ⟨hk.1, by rw [hl]; exact hk.2⟩, hs, hv⟩

theorem candidate_honest_sign_cases (hl : candidate.layout.publicKey = 32) (sk : SecretKey)
    (msg : Message) (h : SignPremises sk msg) (oracle : Hash) :
    ∃ (step : Picked → BitVec 256 → Loop.Body),
      (evalWithAnswerFn oracle ((plan sk step).program (initialState candidate .sign (sk, msg))) =
          none →
        (evalWithAnswerFn oracle (candidate.honest sk msg)).success = false ∧
        (evalWithAnswerFn oracle (candidate.honest sk msg)).compressions .keygen =
          (evalWithAnswerFn oracle (candidate.run .keygen sk)).compressions ∧
        (evalWithAnswerFn oracle (candidate.honest sk msg)).compressions .sign =
          (evalWithAnswerFn oracle (candidate.run .sign (sk, msg))).compressions ∧
        (evalWithAnswerFn oracle (candidate.honest sk msg)).compressions .verify = 0) ∧
      (∀ s, evalWithAnswerFn oracle
          ((plan sk step).program (initialState candidate .sign (sk, msg))) = some s →
        ((evalWithAnswerFn oracle (candidate.honest sk msg)).success = true ↔
          (candidate.exec oracle .verify
            (msg, evalWithAnswerFn oracle (Pk.kgPlan (publicTree sk)), s)).exit = .success)) := by
  obtain ⟨step, hout, _, _⟩ := signPremises_run sk msg h oracle
  refine ⟨step, ?_, ?_⟩
  · intro hn
    have hs : (evalWithAnswerFn oracle (candidate.run .sign (sk, msg))).output = none :=
      hout.trans hn
    exact Submission.honest_of_sign_failed candidate oracle sk msg _ (keygenPhysical sk oracle).1 hs
  · intro s hsm
    have hs : (evalWithAnswerFn oracle (candidate.run .sign (sk, msg))).output = some s :=
      hout.trans hsm
    have hx := (Submission.run_sign_output_eq_some_iff candidate oracle (sk, msg) s).1 hs
    rw [candidate_honest_success_iff hl sk msg oracle]
    constructor
    · rintro ⟨sig, ⟨_, hrb⟩, hv⟩
      have hsig : sig = s := hrb.symm.trans hx.2
      subst hsig
      exact hv
    · intro hv
      exact ⟨s, hx, hv⟩

#print axioms candidate_honest_sign_cases
end Alias29.Images.Tree
