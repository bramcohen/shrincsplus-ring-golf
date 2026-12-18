import Alias29SrExecution
import Alias29SrAll

namespace Alias29.Images.Tree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Scheme
open FieldTree.Sr
noncomputable section
set_option maxRecDepth 3500
set_option maxHeartbeats 150000

theorem engines : Engines := by
  intro m
  cases m
  · exact TopE.ms_spec_keygen
  · exact TopE.ms_spec_sign

theorem sharedPhysical (sk : SecretKey) (step : Picked → BitVec 256 → Loop.Body) :
    Shared (plan sk step) Picked.At sk :=
  engines.top sk step

theorem keygenRequired (sk : SecretKey) : Pk.Required (publicTree sk) sk :=
  engines.required sk

theorem keygenPhysical (sk : SecretKey) (oracle : Hash) :
    let actual := evalWithAnswerFn oracle (candidate.run .keygen sk)
    let ideal := Pk.kgPlan (publicTree sk)
    actual.output = some (evalWithAnswerFn oracle ideal) ∧
    actual.compressions = compBlocks oracle ideal ∧
    hashCalls oracle ideal ≤ actual.compressions ∧
    3 ≤ hashCalls oracle ideal ∧ actual.compressions ≤ 491162 ∧
    actual.cycles ≤ 130*actual.compressions+104547687 ∧ actual.cycles ≤ Cycles.keygen :=
  engines.keygen sk oracle
#print axioms sharedPhysical
#print axioms keygenPhysical
end
end Alias29.Images.Tree
