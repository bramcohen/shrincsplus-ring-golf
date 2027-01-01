import SignLogHeadCalls2752
import SignRouteOfferStep
import SignLogCapChildRange2752

/-! The owner root pair: from the scan hit at loc 44 of the owner seek
code, both sides reach the offer entry `l.base` in 5 cycles, through
the branch at loc 90 (`x4 = x6` at the root). A port of
SignLogCapLowerOrient2752 to the owner trees. Cut 7b and 7c of
docs/reduction/Carbon3OwnerWalkLive.md.

Hypotheses: none. -/
namespace Alias29.U2752.LogCap.OwnerWalk.RootOrient
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open SignerLog (image)
open Signer.Scan.Stores.OwnerOffer (Tree)
open TopSeek (loc)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

def pairPC (l : Tree) : Word := loc l.seek 44
private def edge (l : Tree) : Word := l.base - 576
private def jumpL (_ : Tree) : BitVec 32 := 0x0ac0006f
private def jumpR (_ : Tree) : BitVec 32 := 0x0a00006f

private theorem code (l : Tree) : CodeAt image (pairPC l)
    [0x00071863,0x000a0893,0xfe080913,jumpL l,0xfe080893,0x000a0913,jumpR l] := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem branch (l : Tree) : CodeAt image (edge l) [0x24620063] := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

variable {l : Tree} {s : MachineState}

private theorem last (pc : s.pc = (edge l)) (root : s.getReg .x4 = s.getReg .x6) :
    Steps image s 1 1 (s.setPC l.base) := by
  refine LogHeads.Append.one (m := .branch .eq .x4 .x6 576)
    (CodeAt.fetch_at (branch l) 0 _ rfl s (by rw [pc]; exact (BitVec.add_zero _).symm)) rfl rfl ?_
  simp only [Micro.exec,CmpOp.eval,beq_iff_eq,if_pos root,pc]
  cases l <;> rfl

def placed (l : Tree) (s : MachineState) (a b : Word) :=
  ((s.setReg .x17 a).setReg .x18 b).setPC l.base

theorem left {p : Word} (pc : s.pc = (pairPC l))
    (root : s.getReg .x4 = s.getReg .x6) (partner : s.getReg .x16 = p+32)
    (side : s.getReg .x14 = 0) :
    Steps image s 5 5 (placed l s (s.getReg .x20) p) := by
  let u := s.setPC ((pairPC l)+4)
  have first : Steps image s 1 1 u := by
    refine LogHeads.Append.one (m := .branch .ne .x14 .x0 16)
      (CodeAt.fetch_at (code l) 0 _ rfl s (by rw [pc]; exact (BitVec.add_zero _).symm)) rfl rfl ?_
    simp only [Micro.exec,CmpOp.eval,show s.getReg .x0 = 0 from rfl,
      bne_iff_ne,if_neg (not_not.mpr side),pc] <;> rfl
  have sub : s.getReg .x16 + 18446744073709551584 = p := by
    rw [partner, BitVec.add_assoc]
    exact BitVec.add_zero _
  let v := (u.setReg .x17 (s.getReg .x20)).setPC ((pairPC l)+8)
  have sec : Steps image u 1 1 v := by
    refine LogHeads.Append.one (m := .alu .x17 .add (.reg .x20) (.imm 0))
      (CodeAt.fetch_at (code l) 1 _ rfl u rfl) rfl rfl ?_
    change some ((u.setReg .x17 (s.getReg .x20 + 0)).setPC ((pairPC l)+4+4)) = _
    rw [show s.getReg .x20 + 0 = s.getReg .x20 from BitVec.add_zero _,BitVec.add_assoc]
    rfl
  let w := (v.setReg .x18 p).setPC ((pairPC l)+12)
  have third : Steps image v 1 1 w := by
    refine LogHeads.Append.one (m := .alu .x18 .add (.reg .x16) (.imm 18446744073709551584))
      (CodeAt.fetch_at (code l) 2 _ rfl v rfl) rfl rfl ?_
    change some ((v.setReg .x18 (s.getReg .x16 + 18446744073709551584)).setPC ((pairPC l)+8+4)) = _
    rw [sub,BitVec.add_assoc]
    rfl
  have fourth : Steps image w 1 1 (w.setPC (edge l)) := by
    refine LogHeads.Append.one (m := .jal .x0 ((edge l) - ((pairPC l)+12)))
      (CodeAt.fetch_at (code l) 3 _ rfl w rfl) ?_ (by cases l <;> rfl) ?_
    · cases l <;> rfl
    · change some (w.setPC (((pairPC l)+12) + ((edge l) - ((pairPC l)+12)))) = _
      rw [BitVec.add_comm ((pairPC l)+12),BitVec.sub_add_cancel]
  exact (((first.trans sec).trans third).trans fourth).trans
    (last (l := l) (s := w.setPC (edge l)) rfl root)

theorem right {p : Word} (pc : s.pc = (pairPC l))
    (root : s.getReg .x4 = s.getReg .x6) (partner : s.getReg .x16 = p+32)
    (side : s.getReg .x14 ≠ 0) :
    Steps image s 5 5 (placed l s p (s.getReg .x20)) := by
  let u := s.setPC ((pairPC l)+16)
  have first : Steps image s 1 1 u := by
    refine LogHeads.Append.one (m := .branch .ne .x14 .x0 16)
      (CodeAt.fetch_at (code l) 0 _ rfl s (by rw [pc]; exact (BitVec.add_zero _).symm)) rfl rfl ?_
    simp only [Micro.exec,CmpOp.eval,show s.getReg .x0 = 0 from rfl,
      bne_iff_ne,if_pos side,pc] <;> rfl
  have sub : s.getReg .x16 + 18446744073709551584 = p := by
    rw [partner, BitVec.add_assoc]
    exact BitVec.add_zero _
  let v := (u.setReg .x17 p).setPC ((pairPC l)+20)
  have sec : Steps image u 1 1 v := by
    refine LogHeads.Append.one (m := .alu .x17 .add (.reg .x16) (.imm 18446744073709551584))
      (CodeAt.fetch_at (code l) 4 _ rfl u rfl) rfl rfl ?_
    change some ((u.setReg .x17 (s.getReg .x16 + 18446744073709551584)).setPC ((pairPC l)+16+4)) = _
    rw [sub,BitVec.add_assoc]
    rfl
  let w := (v.setReg .x18 (s.getReg .x20)).setPC ((pairPC l)+24)
  have third : Steps image v 1 1 w := by
    refine LogHeads.Append.one (m := .alu .x18 .add (.reg .x20) (.imm 0))
      (CodeAt.fetch_at (code l) 5 _ rfl v rfl) rfl rfl ?_
    change some ((v.setReg .x18 (s.getReg .x20 + 0)).setPC ((pairPC l)+20+4)) = _
    rw [show s.getReg .x20 + 0 = s.getReg .x20 from BitVec.add_zero _,BitVec.add_assoc]
    rfl
  have fourth : Steps image w 1 1 (w.setPC (edge l)) := by
    refine LogHeads.Append.one (m := .jal .x0 ((edge l) - ((pairPC l)+24)))
      (CodeAt.fetch_at (code l) 6 _ rfl w rfl) ?_ (by cases l <;> rfl) ?_
    · cases l <;> rfl
    · change some (w.setPC (((pairPC l)+24) + ((edge l) - ((pairPC l)+24)))) = _
      rw [BitVec.add_comm ((pairPC l)+24),BitVec.sub_add_cancel]
  exact (((first.trans sec).trans third).trans fourth).trans
    (last (l := l) (s := w.setPC (edge l)) rfl root)

#print axioms left
#print axioms right
end Alias29.U2752.LogCap.OwnerWalk.RootOrient
