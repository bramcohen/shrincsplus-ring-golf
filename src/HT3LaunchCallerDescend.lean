import HT3Workspace2752

/-! Statement and proofs; built by the lead before landing.

A seek step that keeps its memory carries the caller state of the launch forward. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

variable {entry u z : MachineState}

theorem CallerState.descend (a : CallerState entry u) (k : TopSeek.Kept u z) :
    CallerState entry z :=
  a.move (k.regs .x2 (by decide)) (CallerFrame.descend k)

#print axioms CallerState.descend
end Alias29.U2752.HT3.Launch
