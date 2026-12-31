import SignLogCapChildSharedRun2752

/-! See docs/reduction/SignLogCapChildSharedRows2752.md. -/
namespace Alias29.U2752.Signer.Scan.RingRows.RecordBound.Shared
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Wire (query_word unpackWord)
open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge)
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 18000

variable {s t u v : MachineState} {i j k d n b : Nat} {h g : Hash}

theorem via {after : MachineState → MachineState} {state : Hash → MachineState}
    (run : ∀ g, Charge g s (after (state g)) 1 n)
    (same : ∀ g, Same h g → state g = state h) : SharedRun h s (after (state h)) 1 n := by
  intro g eq
  rw [← same g eq]
  exact run g

end Alias29.U2752.Signer.Scan.RingRows.RecordBound.Shared
