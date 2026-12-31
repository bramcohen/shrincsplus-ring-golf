import HT3WalkJoinPending
import Top2752ScanJoinBatch

/-! Statement and proofs; built by the lead before landing.

After a join batch the three output words of the next lower frame are still at their start values. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists capacity)
set_option autoImplicit false

theorem join_output_reads {b : Word} {T : Leaves} {j : Nat} {s t : MachineState} {H' : Heap}
    {cost : ExecCost} (lo : 3 ≤ j) (hj : j < 412)
    (jo : JoinBatchOut b T j s t H' cost) (pend : PendingOutputs s j) :
    TopBatch.read t (0x92000 + 64 * (j - 1) + 48) = outAt (j - 1) ∧
    TopBatch.read t (0x92000 + 64 * (j - 1) + 56) = outAt (j - 1) + 4 * HT3.Frames.capacity (j - 1) ∧
    TopBatch.read t (0x92000 + 64 * (j - 1) + 52) = outAt (j - 1) := by
  obtain ⟨o1, o2, o3⟩ := join_pending (by omega) hj jo pend (j - 1) (by omega) le_rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [frame_read t (by omega : j - 1 < 824) (show 48 < 64 by decide) rfl 0 (by decide) (by omega)]
    exact o1
  · rw [frame_read t (by omega : j - 1 < 824) (show 56 < 64 by decide) rfl 0 (by decide) (by omega)]
    exact o3
  · rw [frame_read t (by omega : j - 1 < 824) (show 48 < 64 by decide) rfl 1 (by decide) (by omega)]
    exact o2

#print axioms join_output_reads
end Alias29.U2752.Top.Mem
