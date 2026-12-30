import SignLogCapReturnChild2752
import SignLogHeadChain2752

/-! Exact ordinary cost of advancing END on the successful path.
See LogCapOwnerMeter2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Stores.OwnerOffer (Tree)
open SignerLog (image)
open TopSeek (loc Span)
open LogHeads.Append (one)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

variable {l : Tree} {s t : MachineState} {d : Word}

theorem finishOwner (pc : s.pc = (Site.owner l).insertPC+48)
    (span : Span (s.getReg .x4) 64) (lazy : s.getReg .x7 = 0) :
    Steps image s 3 3 ((Site.owner l).returned s) := by
  let z := Site.owner l
  let base := z.insertPC+48
  have site : CodeAt image base [0x02040813,0x01022223,0xe00380e3] := by
    dsimp only [base,z]; cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  let a := (s.setReg .x16 (s.getReg .x8+32)).setPC (base+4)
  have add : Steps image s 1 1 a := by
    refine one (m := .alu .x16 .add (.reg .x8) (.imm 32))
      (CodeAt.fetch_at site 0 _ rfl s (by rw [BitVec.add_zero]; exact pc)) rfl rfl ?_
    rw [Micro.exec,pc] <;> rfl
  let v := (a.setWord32 (s.getReg .x4+4) ((s.getReg .x8+32).truncate 32)).setPC (base+8)
  have store : Steps image a 1 1 v := by
    refine one (m := .store .w .x4 .x16 4) (CodeAt.fetch_at site 1 _ rfl a rfl) rfl rfl ?_
    have valid : accessValid (a.getReg .x4+4) 4 = true := span.load 4 (by decide) (by decide)
    rw [Micro.exec,StoreKind.width,if_pos valid,show a.pc = base+4 from rfl,BitVec.add_assoc] <;> rfl
  have jump : Steps image v 1 1 (z.returned s) := by
    refine one (m := .branch .eq .x7 .x0 (loc z.seek 18 - (base+8)))
      (CodeAt.fetch_at site 2 _ rfl v rfl) ?_ rfl ?_
    · dsimp only [base,z]; cases l <;> rfl
    · have pass : v.getReg .x7 = v.getReg .x0 := lazy
      simp only [Micro.exec,CmpOp.eval,beq_iff_eq,if_pos pass]
      rw [show v.pc = base + 8 from rfl,BitVec.add_comm (base + 8),BitVec.sub_add_cancel]
      rfl
  exact (add.trans store).trans jump

#print axioms finishOwner
end Alias29.U2752.LogHeads.Bucket.Site
