import HT3LaunchFourthStore2752
import LeafAllChain

/-! Statement and proofs; built by the lead before landing.

The run from the fourth tip through the fresh entry takes 68 steps and one HASH block. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem FreshEntry.run {m : Mode} {h : Hash} {v u : MachineState} {node dest : Word}
    {a : BitVec 256} (e : FreshEntry m h v u node dest a) : Runs m h v u 68 215 1 := by
  obtain ⟨t,steps,_,_,_,run,_⟩ := e.trace
  exact LeafAll.price_eq (LeafAll.join (LeafAll.steps steps) run) (by omega) (by omega) rfl

#print axioms FreshEntry.run
end Alias29.U2752.HT3.Launch
