import SignPartialStrict
import CandidateTermination

/-! UNTESTED. The candidate sign run tied to the same plan as the strict cycle limit. For a plan
`plan sk step` with the exact `attempts` and `guard` premises, `Startup.run` applied to `sign_links`
gives the output equal to the plan's output (the none outcome retained), the compressions equal to the
plan's blocks, and the cycles strictly below `CYCLE_LIMIT`. `signPremises_run` retains the step and
guard witnesses of `SignPremises` together with these facts for that same step, so no independent
witness is chosen. -/

namespace Alias29.Images.Tree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Scheme Startup
open FieldTree.Sr

theorem sign_run_output (sk : SecretKey) (msg : Message)
    (step : Picked → BitVec 256 → Loop.Body) (P : Picked → BitVec 256 → Loop.Guard)
    (attempts : ∀ v a, Loop.Implements ((plan sk step).step v a)
      (stream (initialState candidate .sign (sk, msg)) a) (P v a))
    (guard : ∀ v u, Pass (initialState candidate .sign (sk, msg)) u
        ((plan sk step).left v) ((plan sk step).right v) →
      Picked.At v u → ∀ t, Loaded (st10 u) t ((plan sk step).left v) ((plan sk step).right v) →
        ∀ a, P v a (done t a))
    (oracle : Hash) :
    (evalWithAnswerFn oracle (candidate.run .sign (sk, msg))).output =
        evalWithAnswerFn oracle ((plan sk step).program (initialState candidate .sign (sk, msg))) ∧
      (evalWithAnswerFn oracle (candidate.run .sign (sk, msg))).compressions =
        compBlocks oracle ((plan sk step).program (initialState candidate .sign (sk, msg))) ∧
      (evalWithAnswerFn oracle (candidate.run .sign (sk, msg))).cycles < CYCLE_LIMIT := by
  have h := Alias29.Images.Startup.run (sign_links sk msg step P attempts guard) oracle
  exact ⟨h.1, h.2.1, h.2.2.2.2.2⟩

theorem signPremises_run (sk : SecretKey) (msg : Message) (h : SignPremises sk msg)
    (oracle : Hash) :
    ∃ (step : Picked → BitVec 256 → Loop.Body),
      (evalWithAnswerFn oracle (candidate.run .sign (sk, msg))).output =
          evalWithAnswerFn oracle ((plan sk step).program (initialState candidate .sign (sk, msg))) ∧
        (evalWithAnswerFn oracle (candidate.run .sign (sk, msg))).compressions =
          compBlocks oracle ((plan sk step).program (initialState candidate .sign (sk, msg))) ∧
        (evalWithAnswerFn oracle (candidate.run .sign (sk, msg))).cycles < CYCLE_LIMIT := by
  obtain ⟨step, P, hatt, hg⟩ := h
  exact ⟨step, sign_run_output sk msg step P hatt hg oracle⟩

#print axioms signPremises_run
end Alias29.Images.Tree
