import SignPlanOutput
import CandidateKeygenCharge
import HonestSignCharge

/-! UNTESTED. The honest sign charge of the candidate is its sign plan's compression blocks. Keygen
succeeds with `eval (kgPlan (publicTree sk))` (`keygenPhysical`), so the sign stage is reached
(`honest_sign_charge_of_reached`) and charges the sign run's compressions, which are `compBlocks`
of the plan program from `signPremises_run`; the none outcome of the plan is retained. -/

namespace Alias29.Images.Tree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Scheme Startup
open FieldTree.Sr

theorem candidate_honest_sign_charge (sk : SecretKey) (msg : Message) (h : SignPremises sk msg)
    (oracle : Hash) :
    ∃ (step : Picked → BitVec 256 → Loop.Body),
      (evalWithAnswerFn oracle (candidate.honest sk msg)).compressions .sign =
        compBlocks oracle ((plan sk step).program (initialState candidate .sign (sk, msg))) := by
  obtain ⟨step, -, hc, -⟩ := signPremises_run sk msg h oracle
  refine ⟨step, ?_⟩
  rw [Submission.honest_sign_charge_of_reached candidate oracle sk msg _ (keygenPhysical sk oracle).1]
  exact hc

#print axioms candidate_honest_sign_charge
end Alias29.Images.Tree
