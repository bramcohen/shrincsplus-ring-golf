import SignLogHeadSites2752
import SignStoreOwnerTree

/-! Commit END on the paid path and return to the resumed search.
See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Append (one)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {s : MachineState} {d : Height}

def commitWords : List (BitVec 32) := [0x02040813,0x01022223,0xe00380e3]

def committed (d : Height) (s : MachineState) :=
  (((s.setReg .x16 (s.getReg .x8+32)).setWord32 (s.getReg .x4+4)
    ((s.getReg .x8+32).truncate 32))).setPC (d.seek+72)

theorem commit_at (d : Height) : CodeAt SignerLog.image (d.seek+576) commitWords := by
  cases d <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem commit_step {im : Image} (site : CodeAt im (d.seek+576) commitWords)
    (pc : s.pc = d.seek+576) (valid : accessValid (s.getReg .x4+4) 4 = true)
    (paid : s.getReg .x7 = 0) : Steps im s 3 3 (committed d s) := by
  let a := (s.setReg .x16 (s.getReg .x8+32)).setPC (d.seek+576+4)
  have add : Steps im s 1 1 a := by
    refine one (m := .alu .x16 .add (.reg .x8) (.imm 32))
      (CodeAt.fetch_at site 0 _ rfl s (pc.trans (BitVec.add_zero _).symm)) rfl rfl ?_
    rw [Micro.exec,pc]
    rfl
  let b := (a.setWord32 (s.getReg .x4+4) ((s.getReg .x8+32).truncate 32)).setPC (d.seek+576+8)
  have store : Steps im a 1 1 b := by
    refine one (m := .store .w .x4 .x16 4) (CodeAt.fetch_at site 1 _ rfl a rfl) rfl rfl ?_
    rw [Micro.exec,StoreKind.width,show a.getReg .x4 = s.getReg .x4 from rfl,if_pos valid]
    cases d <;> rfl
  have branch : Steps im b 1 1 (committed d s) := by
    refine one (m := .branch .eq .x7 .x0 0xfffffffffffffe00)
      (CodeAt.fetch_at site 2 _ rfl b rfl) rfl rfl ?_
    change some (b.setPC (if s.getReg .x7 == 0#64 then b.pc+0xfffffffffffffe00 else b.pc+4)) = _
    have take : (s.getReg .x7 == 0#64) = true := by rw [paid]; rfl
    have dest : b.pc + 0xfffffffffffffe00 = d.seek+72 := by
      change d.seek+576+8+0xfffffffffffffe00 = d.seek+72
      cases d <;> decide
    rw [if_pos take,dest]
    rfl
  exact (add.trans store).trans branch

#print axioms commit_at
#print axioms commit_step
end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
