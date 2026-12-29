import HT3LaunchOffer2752
import HT3WorkspaceFrame

/-! Statement and proofs; built by the lead before landing.

The tip offer leaves the caller's memory unchanged. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {h : Hash} {u v : MachineState} {a d : Word} {j n : Nat}

theorem Offered.callerFrame (b : Offered m h u v j a d n) : CallerFrame u v :=
  fun q bq => b.keep q bq.packet (bq.record b.input.high)

#print axioms Offered.callerFrame
end Alias29.U2752.HT3.Launch.Group
