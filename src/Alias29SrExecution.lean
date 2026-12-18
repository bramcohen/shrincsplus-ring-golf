import Alias29SrOuter
namespace Alias29.Images.Tree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Scheme
open FieldTree.Sr
noncomputable section
set_option maxRecDepth 3600
set_option maxHeartbeats 150000

def Engines := ∀ m : Mode, MsSpec3 m.image m.ms_search

theorem Engines.top (eng : Engines) (sk : SecretKey) (step : Picked → BitVec 256 → Loop.Body) :
    Shared (plan sk step) Picked.At sk :=
  sharedWithSearch (fun m => concreteSearch sk step (eng m)) rfl

def publicTree (sk : SecretKey) : OracleComp HashSpec Pk.Top :=
  Option.map (fun p : Picked => (topWord p.pair.1, topWord p.pair.2)) <$> root sk

theorem Engines.required (eng : Engines) (sk : SecretKey) : Pk.Required (publicTree sk) sk :=
  key (eng.top sk fun _ _ _ _ => pure .stop)

theorem Engines.keygen (eng : Engines) (sk : SecretKey) (oracle : Hash) :
    let actual := evalWithAnswerFn oracle (candidate.run .keygen sk)
    let ideal := Pk.kgPlan (publicTree sk)
    actual.output = some (evalWithAnswerFn oracle ideal) ∧
    actual.compressions = compBlocks oracle ideal ∧
    hashCalls oracle ideal ≤ actual.compressions ∧
    3 ≤ hashCalls oracle ideal ∧ actual.compressions ≤ 491162 ∧
    actual.cycles ≤ 130*actual.compressions+104547687 ∧ actual.cycles ≤ Cycles.keygen :=
  Pk.kgPhysical (eng.required sk) oracle

#print axioms Engines.keygen
end
end Alias29.Images.Tree
