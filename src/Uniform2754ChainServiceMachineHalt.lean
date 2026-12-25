import Uniform2754ChainServiceMachinePath
import Alias29Sim
namespace Alias29.U2754.Images.Kept.Screen.Machine.Segment
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base (execute_halt)
set_option Elab.async false
set_option maxHeartbeats 180000
set_option maxRecDepth 2800
attribute [local irreducible] Riscv.execute initialState readOutput evalWithAnswerFn calls

theorem halt {S : Submission} {p : Program} {i : Input S.sizes p} {h : Hash}
    {t : MachineState} {k c q : ℕ}
    (a : Segment (S.image p) h (initialState S p i) t k c q)
    (fuel : k < CYCLE_LIMIT) (hf : fetch (S.image p) t = some (.base .ECALL))
    (ht : t.getReg .x5 = 1#64) :
    let z := evalWithAnswerFn h (S.run p i)
    z.output = (if t.getReg .x10 = 0 then some (readOutput S.sizes S.layout p t) else none) ∧
    z.cycles = c+130*q+1 ∧ z.compressions = q ∧ calls h (S.run p i) = q := by
  have eq : CYCLE_LIMIT - (k+1) + 1 + k = CYCLE_LIMIT := by omega
  obtain ⟨result,cost⟩ := a (CYCLE_LIMIT - (k+1) + 1)
  rw [eq,execute_halt _ hf ht,evalWithAnswerFn_pure] at result
  rw [eq,execute_halt _ hf ht,calls_pure,Nat.add_zero] at cost
  dsimp only
  unfold Submission.run
  rw [evalWithAnswerFn_bind,calls_bind,result,cost,calls_pure,evalWithAnswerFn_pure]
  by_cases e : t.getReg .x10 = 0 <;> simp [Execution.charge,e]
#print axioms halt
end Alias29.U2754.Images.Kept.Screen.Machine.Segment
