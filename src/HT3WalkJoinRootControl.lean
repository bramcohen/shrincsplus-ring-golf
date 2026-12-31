import HT3WalkJoinSaved
import TopBatchSearch2752

/-! Statement and proofs; built by the lead before landing.

After the join at the root pair the machine sits at the combine step with both frame registers at frame one and the signer link saved. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr)
set_option autoImplicit false

theorem join_root_control {T : Leaves} {s t : MachineState} {H' : Heap} {cost : ExecCost}
    (jo : JoinBatchOut 0x5808 T 2 s t H' cost) (saved : TopCall.Saved s 0x1010) :
    t.pc = TopCombine.loc 0x5808 318 ∧ t.getReg .x4 = addr 1 ∧ t.getReg .x6 = addr 1 ∧
      TopCall.Saved t 0x1010 := by
  refine ⟨?_, jo.frame, jo.env.root, join_saved le_rfl (by decide) jo saved⟩
  rw [jo.pc, if_pos rfl]
  exact TopBatch.combinePC 0x5808

#print axioms join_root_control
end Alias29.U2752.Top.Mem
