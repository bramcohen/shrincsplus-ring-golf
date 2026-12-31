import HT3LaunchLeftCompare2752
import HT3WorkspaceFrame

/-! Statement and proofs; built by the lead before landing.

The left comparison leaves the caller's memory unchanged. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {u v : MachineState} {j : Nat} {d r : Word}

theorem LeftCompared.callerFrame (c : LeftCompared m u v j d r) (hj : j ≤ 824) :
    CallerFrame u v := fun q b => c.keep q (b.cursor hj)

#print axioms LeftCompared.callerFrame
end Alias29.U2752.HT3.Launch.Group
