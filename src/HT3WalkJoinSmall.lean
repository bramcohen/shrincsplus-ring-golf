import Top2752ScanIndices
import Top2752ScanFlatten

/-! Statement and proofs; built by the lead before landing.

At a join frame of the retry descent the saved entries have small indices. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
set_option autoImplicit false

theorem join_small {x : Half} {s : MachineState} {H : Heap} {j : Nat}
    (idx : FirstIndices (.retry x)) (d : Descending s (retryHeap x) H j)
    (lo : 2 ≤ j) (_hi : j < 412) : SmallLR (H j).es := by
  rw [(d.pending j lo le_rfl).1]
  exact retry_smallLR idx j

#print axioms join_small
end Alias29.U2752.Top.Mem
