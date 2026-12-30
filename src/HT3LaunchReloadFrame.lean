import HT3LaunchReload2752
import HT3WorkspaceFrame

/-! Statement and proofs; built by the lead before landing.

A reload keeps every caller address: it writes only the two cursor words of frames 128 and 256. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Reload.callerFrame {m : Mode} {s z u : MachineState} (b : Reload m s z u) :
    CallerFrame z u := by
  intro q bq
  exact b.keep q (bq.cursor (by decide)) (bq.cursor (by decide))

#print axioms Reload.callerFrame
end Alias29.U2752.HT3.Launch.Group
