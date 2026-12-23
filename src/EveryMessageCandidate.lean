import EveryMessageUniv
import CandidateHonestReadback

/-! UNTESTED. Every-message evaluation for the candidate. With `candidate.layout.publicKey = 32`,
every message succeeds exactly when for each message some signature is read back from a successful
sign run and verify accepts `(message, keygen plan key, signature)`: one actual public key,
`eval (kgPlan (publicTree sk))`, shared by all messages. With `SignPremises` for every message, a
successful message also has its plan witness: a step whose plan output is some signature `s` and
verify accepts `(message, same key, s)`. -/

namespace Alias29.Images.Tree
open ShrincsGolf ShrincsGolf.Riscv OracleComp
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Scheme Startup
open FieldTree.Sr

theorem candidate_every_true_iff (hl : candidate.layout.publicKey = 32) (sk : SecretKey)
    (oracle : Hash) :
    evalWithAnswerFn oracle (candidate.everyMessageSucceeds sk) = true ↔
      ∀ m : Message, ∃ sig : Bytes candidate.sizes.signature,
        ((candidate.exec oracle .sign (sk, m)).exit = .success ∧
          Riscv.readBuffer (candidate.exec oracle .sign (sk, m)).state
            candidate.layout.signature candidate.sizes.signature = sig) ∧
        (candidate.exec oracle .verify
          (m, evalWithAnswerFn oracle (Pk.kgPlan (publicTree sk)), sig)).exit = .success := by
  rw [Submission.every_true_iff]
  exact forall_congr' fun m => candidate_honest_success_iff hl sk m oracle

theorem candidate_every_plan_witness (hl : candidate.layout.publicKey = 32) (sk : SecretKey)
    (oracle : Hash) (h : ∀ m, SignPremises sk m)
    (hev : evalWithAnswerFn oracle (candidate.everyMessageSucceeds sk) = true) (m : Message) :
    ∃ (step : Picked → BitVec 256 → Loop.Body) (s : Loop.Sig),
      evalWithAnswerFn oracle ((plan sk step).program (initialState candidate .sign (sk, m))) =
          some s ∧
        (candidate.exec oracle .verify
          (m, evalWithAnswerFn oracle (Pk.kgPlan (publicTree sk)), s)).exit = .success := by
  have hm := (Submission.every_true_iff candidate oracle sk).1 hev m
  obtain ⟨step, hnone, hsome⟩ := candidate_honest_sign_cases hl sk m (h m) oracle
  cases hp : evalWithAnswerFn oracle ((plan sk step).program (initialState candidate .sign (sk, m))) with
  | none =>
      have := (hnone hp).1
      rw [hm] at this
      exact absurd this (by decide)
  | some s => exact ⟨step, s, hp, ((hsome s hp).1 hm)⟩

#print axioms candidate_every_plan_witness
end Alias29.Images.Tree
