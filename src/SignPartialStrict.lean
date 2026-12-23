import SignSharedLinks
import SignCyclesStrict

/-! UNTESTED. Candidate sign strict cycle limit with `Shared` discharged: for every key, message and
attempt step, the cycles are below `CYCLE_LIMIT` once only the exact `attempts` and `guard`
premises hold. -/

namespace Alias29.Images.Tree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Scheme Startup
open FieldTree.Sr

theorem sign_cycles_lt_of_attempts (sk : SecretKey) (msg : Message)
    (step : Picked → BitVec 256 → Loop.Body) (P : Picked → BitVec 256 → Loop.Guard)
    (attempts : ∀ v a, Loop.Implements ((plan sk step).step v a)
      (stream (initialState candidate .sign (sk, msg)) a) (P v a))
    (guard : ∀ v u, Pass (initialState candidate .sign (sk, msg)) u
        ((plan sk step).left v) ((plan sk step).right v) →
      Picked.At v u → ∀ t, Loaded (st10 u) t ((plan sk step).left v) ((plan sk step).right v) →
        ∀ a, P v a (done t a))
    (oracle : Hash) :
    (evalWithAnswerFn oracle (candidate.run .sign (sk, msg))).cycles < CYCLE_LIMIT :=
  Alias29.Images.Startup.candidate_sign_cycles_lt (sign_links sk msg step P attempts guard) oracle

#print axioms sign_cycles_lt_of_attempts
end Alias29.Images.Tree
