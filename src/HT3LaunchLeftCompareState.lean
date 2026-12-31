import HT3LaunchLeftCompareFrame
import HT3Workspace2752

/-! Statement and proofs; built by the lead before landing.

The left comparison carries the caller state of the launch from before to after. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {entry u v : MachineState} {j : Nat} {d r : Word}

theorem LeftCompared.callerState (c : LeftCompared m u v j d r) (hj : j ≤ 824)
    (a : CallerState entry u) : CallerState entry v :=
  a.move (c.regs .x2 (by decide)) (c.callerFrame hj)

#print axioms LeftCompared.callerState
end Alias29.U2752.HT3.Launch.Group
