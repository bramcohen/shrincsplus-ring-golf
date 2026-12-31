import HT3LaunchRefill1282752
import HT3LaunchAppendPair2752
import HT3WorkspaceFrame
import HT3Workspace2752

/-! Statement and proofs; built by the lead before landing.

The 256 return keeps every caller address and carries the caller state of the launch forward. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Return256.callerFrame {m : Mode} {h : Hash} {s t v u : MachineState}
    (a : Return256 m h s t v u) : CallerFrame t u :=
  CallerFrame.inserted a.append.inserted a.input.frame (by decide)
    (by rw [a.input.slot]; decide)

theorem Return256.callerState {m : Mode} {h : Hash} {entry s t v u : MachineState}
    (a : Return256 m h s t v u) (state : CallerState entry t) : CallerState entry u :=
  state.move (a.append.inserted.regs .x2 (by decide)) a.callerFrame

#print axioms Return256.callerFrame
#print axioms Return256.callerState
end Alias29.U2752.HT3.Launch.Group
