import HT3LaunchRetry2752

/-! Statement and proofs; built by the lead before landing.

A retry of the draw runs in 66 steps. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Retry.steps {m : Mode} {s z y : MachineState} (a : Retry m s z y) :
    Steps m.image z 66 66 y := by
  obtain ⟨p,q,down,_,_,_,drain,_,last,_⟩ := a.trace
  exact (down.trans drain).trans last

#print axioms Retry.steps
end Alias29.U2752.HT3.Launch.Group
