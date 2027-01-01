import HT3WorkspaceFrame
import HT3FirstReturn2752

/-! Statement and proofs; built by the lead before landing.

The first parent leaves the caller's memory unchanged. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
set_option autoImplicit false

theorem CallerFrame.firstParent {u w : MachineState} (p : FirstEntry.Parent u w) :
    CallerFrame u w :=
  fun _ b => p.keep _ (b.frame (j := 512) (by decide)) (b.cursor (j := 256) (by decide))

#print axioms CallerFrame.firstParent
end Alias29.U2752.HT3.Launch
