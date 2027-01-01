import Top2752InitialSeek
import Top2752ScanRetry

/-! Statement and proofs; built by the lead before landing.

After the frame install exit, every frame has its output pointers pending. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists)
set_option autoImplicit false

theorem installed_pending {u t : MachineState} (e : Alias29.U2752.HT3.Frames.Exit 0x583c u t) :
    PendingOutputs t 823 := by
  intro i lo hi
  have h8 : i < 824 := by omega
  exact output_of_fields h8 (e.heap.readback i lo (by omega))

#print axioms installed_pending
end Alias29.U2752.Top.Mem
