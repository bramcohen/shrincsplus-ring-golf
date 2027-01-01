import Top2752ScanTipEnd
import Top2752ScanJoinBatch

/-! Statement and proofs; built by the lead before landing.

After a join below the root pair the machine sits at the join loop head in the next frame in join mode. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr)
set_option autoImplicit false

theorem join_next_control {b : Word} {T : Leaves} {j : Nat} {s t : MachineState} {H' : Heap}
    {cost : ExecCost} (lo : 3 ≤ j) (hi : j < 412) (jo : JoinBatchOut b T j s t H' cost) :
    t.pc = TopCombine.loc b 141 ∧ t.getReg .x4 = addr (j - 1) ∧ t.getReg .x7 = 1 := by
  have ne : j ≠ 2 := by omega
  refine ⟨?_, jo.frame, ?_⟩
  · rw [jo.pc, if_neg ne]
    exact seek_pc b
  · rw [jo.mode, if_neg ne]

#print axioms join_next_control
end Alias29.U2752.Top.Mem
