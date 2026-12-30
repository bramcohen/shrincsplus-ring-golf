import HT3LaunchOfferFrame
import HT3Workspace2752

/-! Statement and proofs; built by the lead before landing.

A tip offer carries the caller state of the launch forward. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Offered.callerState {m : Mode} {h : Hash} {entry u v : MachineState} {j n : Nat}
    {a d : Word} (b : Offered m h u v j a d n) (state : CallerState entry u) :
    CallerState entry v :=
  state.move (b.regs .x2 (by simp)) b.callerFrame

#print axioms Offered.callerState
end Alias29.U2752.HT3.Launch.Group
