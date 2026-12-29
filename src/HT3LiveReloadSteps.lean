import HT3LaunchReload2752

/-! Statement and proofs; built by the lead before landing.

A reload of the draw runs in 114 steps. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Reload.steps {m : Mode} {s z y : MachineState} (a : Reload m s z y) :
    Steps m.image z 114 114 y := by
  obtain ⟨p,q,up,_,_,drain,_,last,_⟩ := a.trace
  exact (up.trans drain).trans last

#print axioms Reload.steps
end Alias29.U2752.HT3.Launch.Group
