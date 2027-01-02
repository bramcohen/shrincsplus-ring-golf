import SignLogHeadCalls2752
import SignRouteOfferStep

/-! Exact step version of the lower paths in SignLogCapRoute2752.
See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter.Orient
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open SignerLog (image)
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall (parent)
open LogHeads (pairPC)
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

private def edge (l : Layer) := (parent l).base - 576
private def jumpL : Layer → BitVec 32
  | .ht0 => 0x0d00006f
  | _ => 0x1100006f

private def jumpR : Layer → BitVec 32
  | .ht0 => 0x0c40006f
  | _ => 0x1040006f

private theorem code (l : Layer) : CodeAt image (pairPC l)
    [0x00071863,0x000a0893,0xfe080913,jumpL l,0xfe080893,0x000a0913,jumpR l] := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem branch (l : Layer) : CodeAt image (edge l) [0x24620063] := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

variable {l : Layer} {s : MachineState}

theorem orient_last {base : Word} (hb : CodeAt image (base - 576) [0x24620063])
    (pc : s.pc = base - 576) (root : s.getReg .x4 = s.getReg .x6) :
    Steps image s 1 1 (s.setPC base) := by
  refine LogHeads.Append.one (m := .branch .eq .x4 .x6 576)
    (CodeAt.fetch_at hb 0 _ rfl s (by rw [pc]; exact (BitVec.add_zero _).symm)) rfl rfl ?_
  simp only [Micro.exec,CmpOp.eval,beq_iff_eq,if_pos root,pc]
  rw [show (signExtend13 576 : Word) = 576 from rfl,BitVec.sub_add_cancel]

theorem orient_left {pc0 base p : Word} {jL jR : BitVec 32}
    (hc : CodeAt image pc0 [0x00071863,0x000a0893,0xfe080913,jL,0xfe080893,0x000a0913,jR])
    (hb : CodeAt image (base - 576) [0x24620063])
    (djL : (decodeInstruction jL).bind classify = some (.jal .x0 ((base - 576) - (pc0 + 12))))
    (cjL : (decodeInstruction jL).map instructionCycles = some 1)
    (pc : s.pc = pc0) (root : s.getReg .x4 = s.getReg .x6)
    (partner : s.getReg .x16 = p + 32) (side : s.getReg .x14 = 0) :
    Steps image s 5 5 (((s.setReg .x17 (s.getReg .x20)).setReg .x18 p).setPC base) := by
  let u := s.setPC (pc0 + 4)
  have first : Steps image s 1 1 u := by
    refine LogHeads.Append.one (m := .branch .ne .x14 .x0 16)
      (CodeAt.fetch_at hc 0 _ rfl s (by rw [pc]; exact (BitVec.add_zero _).symm)) rfl rfl ?_
    simp only [Micro.exec,CmpOp.eval,show s.getReg .x0 = 0 from rfl,
      bne_iff_ne,if_neg (not_not.mpr side),pc] <;> rfl
  have sub : s.getReg .x16 + 18446744073709551584 = p := by
    rw [partner, BitVec.add_assoc]; exact BitVec.add_zero _
  let v := (u.setReg .x17 (s.getReg .x20)).setPC (pc0 + 8)
  have sec : Steps image u 1 1 v := by
    refine LogHeads.Append.one (m := .alu .x17 .add (.reg .x20) (.imm 0))
      (CodeAt.fetch_at hc 1 _ rfl u rfl) rfl rfl ?_
    change some ((u.setReg .x17 (s.getReg .x20 + 0)).setPC (pc0 + 4 + 4)) = _
    rw [show s.getReg .x20 + 0 = s.getReg .x20 from BitVec.add_zero _,BitVec.add_assoc]
    rfl
  let w := (v.setReg .x18 p).setPC (pc0 + 12)
  have third : Steps image v 1 1 w := by
    refine LogHeads.Append.one (m := .alu .x18 .add (.reg .x16) (.imm 18446744073709551584))
      (CodeAt.fetch_at hc 2 _ rfl v rfl) rfl rfl ?_
    change some ((v.setReg .x18 (s.getReg .x16 + 18446744073709551584)).setPC (pc0 + 8 + 4)) = _
    rw [sub,BitVec.add_assoc]
    rfl
  have fourth : Steps image w 1 1 (w.setPC (base - 576)) := by
    refine LogHeads.Append.one (m := .jal .x0 ((base - 576) - (pc0 + 12)))
      (CodeAt.fetch_at hc 3 _ rfl w rfl) djL cjL ?_
    change some (w.setPC ((pc0 + 12) + ((base - 576) - (pc0 + 12)))) = _
    rw [BitVec.add_comm (pc0 + 12),BitVec.sub_add_cancel]
  exact (((first.trans sec).trans third).trans fourth).trans
    (orient_last hb (s := w.setPC (base - 576)) rfl root)

theorem orient_right {pc0 base p : Word} {jL jR : BitVec 32}
    (hc : CodeAt image pc0 [0x00071863,0x000a0893,0xfe080913,jL,0xfe080893,0x000a0913,jR])
    (hb : CodeAt image (base - 576) [0x24620063])
    (djR : (decodeInstruction jR).bind classify = some (.jal .x0 ((base - 576) - (pc0 + 24))))
    (cjR : (decodeInstruction jR).map instructionCycles = some 1)
    (pc : s.pc = pc0) (root : s.getReg .x4 = s.getReg .x6)
    (partner : s.getReg .x16 = p + 32) (side : s.getReg .x14 ≠ 0) :
    Steps image s 5 5 (((s.setReg .x17 p).setReg .x18 (s.getReg .x20)).setPC base) := by
  let u := s.setPC (pc0 + 16)
  have first : Steps image s 1 1 u := by
    refine LogHeads.Append.one (m := .branch .ne .x14 .x0 16)
      (CodeAt.fetch_at hc 0 _ rfl s (by rw [pc]; exact (BitVec.add_zero _).symm)) rfl rfl ?_
    simp only [Micro.exec,CmpOp.eval,show s.getReg .x0 = 0 from rfl,
      bne_iff_ne,if_pos side,pc] <;> rfl
  have sub : s.getReg .x16 + 18446744073709551584 = p := by
    rw [partner, BitVec.add_assoc]; exact BitVec.add_zero _
  let v := (u.setReg .x17 p).setPC (pc0 + 20)
  have sec : Steps image u 1 1 v := by
    refine LogHeads.Append.one (m := .alu .x17 .add (.reg .x16) (.imm 18446744073709551584))
      (CodeAt.fetch_at hc 4 _ rfl u rfl) rfl rfl ?_
    change some ((u.setReg .x17 (s.getReg .x16 + 18446744073709551584)).setPC (pc0 + 16 + 4)) = _
    rw [sub,BitVec.add_assoc]
    rfl
  let w := (v.setReg .x18 (s.getReg .x20)).setPC (pc0 + 24)
  have third : Steps image v 1 1 w := by
    refine LogHeads.Append.one (m := .alu .x18 .add (.reg .x20) (.imm 0))
      (CodeAt.fetch_at hc 5 _ rfl v rfl) rfl rfl ?_
    change some ((v.setReg .x18 (s.getReg .x20 + 0)).setPC (pc0 + 20 + 4)) = _
    rw [show s.getReg .x20 + 0 = s.getReg .x20 from BitVec.add_zero _,BitVec.add_assoc]
    rfl
  have fourth : Steps image w 1 1 (w.setPC (base - 576)) := by
    refine LogHeads.Append.one (m := .jal .x0 ((base - 576) - (pc0 + 24)))
      (CodeAt.fetch_at hc 6 _ rfl w rfl) djR cjR ?_
    change some (w.setPC ((pc0 + 24) + ((base - 576) - (pc0 + 24)))) = _
    rw [BitVec.add_comm (pc0 + 24),BitVec.sub_add_cancel]
  exact (((first.trans sec).trans third).trans fourth).trans
    (orient_last hb (s := w.setPC (base - 576)) rfl root)

def placed (l : Layer) (s : MachineState) (a b : Word) :=
  ((s.setReg .x17 a).setReg .x18 b).setPC (parent l).base

theorem left {p : Word} (pc : s.pc = (pairPC l))
    (root : s.getReg .x4 = s.getReg .x6) (partner : s.getReg .x16 = p+32)
    (side : s.getReg .x14 = 0) :
    Steps image s 5 5 (placed l s (s.getReg .x20) p) :=
  orient_left (code l) (branch l) (by cases l <;> rfl) (by cases l <;> rfl) pc root partner side

theorem right {p : Word} (pc : s.pc = (pairPC l))
    (root : s.getReg .x4 = s.getReg .x6) (partner : s.getReg .x16 = p+32)
    (side : s.getReg .x14 ≠ 0) :
    Steps image s 5 5 (placed l s p (s.getReg .x20)) :=
  orient_right (code l) (branch l) (by cases l <;> rfl) (by cases l <;> rfl) pc root partner side

end Alias29.U2752.LogHeap.Meter.Orient
