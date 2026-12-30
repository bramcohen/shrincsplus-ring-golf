import Top2752ScanDown

/-! Statement and proofs; built by the lead before landing.

A join batch keeps the untouched output words of every lower frame. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists capacity)
set_option autoImplicit false

theorem join_pending {b : Word} {T : Leaves} {j : Nat} {s t : MachineState} {H' : Heap}
    {cost : ExecCost} (lo : 2 ≤ j) (hj : j < 412)
    (jo : JoinBatchOut b T j s t H' cost) (pend : PendingOutputs s j) :
    PendingOutputs t (j - 1) :=
  fun i first earlier => (pend i first (by omega)).copy
    (jo.mem _ (kept_frame lo hj (by omega) (by omega) (by decide)))
    (jo.mem _ (kept_frame lo hj (by omega) (by omega) (by decide)))

#print axioms join_pending
end Alias29.U2752.Top.Mem
