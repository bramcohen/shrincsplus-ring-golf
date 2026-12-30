import HT3WorkspaceFirst
import HT3Workspace2752

/-! Statement and proofs; built by the lead before landing.

The fifth seek carries the caller state of the launch forward, given that its starting stack pointer is the launch stack pointer. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem FifthSeek.callerState {m : Mode} {h : Hash} {entry s t u z : MachineState}
    (tip : FifthSeek m h s t u z) (stack : u.getReg .x2 = s.getReg .x2)
    (state : CallerState entry u) : CallerState entry z :=
  state.move ((tip.live.regs .x2 (by simp)).trans stack.symm) tip.callerFrame

#print axioms FifthSeek.callerState
end Alias29.U2752.HT3.Launch
