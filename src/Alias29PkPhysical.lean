import Alias29PkExecution
namespace Alias29.Images.Pk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Scheme
noncomputable section
set_option maxRecDepth 3100
set_option maxHeartbeats 85000

def kgResult (e : Execution) : RunResult PublicKey :=
    ⟨if e.exit = .success then some (readBuffer e.state 32 16) else none,e.cycles,e.compressions⟩

theorem byExecution (oracle : Hash) (sk : SecretKey) :
    evalWithAnswerFn oracle (candidate.run .keygen sk) =
      kgResult (evalWithAnswerFn oracle (Riscv.execute Keygen.image CYCLE_LIMIT
        (initialState candidate .keygen sk))) := by
  unfold Submission.run
  rw [evalWithAnswerFn_bind]
  rfl

theorem due {e : Execution} {pk : PublicKey} {b q : Nat} (h : same e pk b q) :
    (kgResult e).output = some pk ∧ (kgResult e).compressions = b ∧
    q ≤ (kgResult e).compressions ∧ 3 ≤ q ∧ (kgResult e).compressions ≤ 491162 ∧
    (kgResult e).cycles ≤ 130*(kgResult e).compressions+104547687 ∧ (kgResult e).cycles ≤ Cycles.keygen := by
  obtain ⟨hx,hp,hb,bc,qb,q3,hc,lim⟩ := h
  rw [← hb] at qb bc hc
  exact ⟨by simp [kgResult,hx,hp],hb,qb,q3,bc,hc,lim⟩

theorem kgPhysical {sk : SecretKey} {tree : OracleComp HashSpec Top}
    (h : Required tree sk) (oracle : Hash) :
    let actual := evalWithAnswerFn oracle (candidate.run .keygen sk)
    actual.output = some (evalWithAnswerFn oracle (kgPlan tree)) ∧
    actual.compressions = compBlocks oracle (kgPlan tree) ∧
    hashCalls oracle (kgPlan tree) ≤ actual.compressions ∧
    3 ≤ hashCalls oracle (kgPlan tree) ∧ actual.compressions ≤ 491162 ∧
    actual.cycles ≤ 130*actual.compressions+104547687 ∧ actual.cycles ≤ Cycles.keygen := by
  rw [byExecution]
  exact due ((kgExecute h).eval oracle)

#print axioms kgPhysical
end
end Alias29.Images.Pk
