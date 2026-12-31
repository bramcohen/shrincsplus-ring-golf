import SignLogCapPop2752
import SignLogHeadCalls2752

/-! See docs/reduction/SignLogCapRoute2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open SignerLog (image)
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open SignerLog.Scan.Offers (boundary)
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall (parent)
open Signer.Scan.Stores.OwnerOffer (Tree)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

inductive Site where
  | lower (l : Layer)
  | owner (t : Tree)

namespace Site

def start : Site → Word
  | .lower l => pairPC l
  | .owner t => t.seek + 176

def dest : Site → Word
  | .lower l => (parent l).base
  | .owner t => t.base

def cut : Site → MachineState → Prop
  | .lower l => boundary l
  | .owner _ => ownerStop

private def edge (z : Site) := z.dest - 576

private def jumpL : Site → BitVec 32
  | .lower .ht0 => 0x0d00006f
  | .lower _ => 0x1100006f
  | .owner _ => 0x0ac0006f

private def jumpR : Site → BitVec 32
  | .lower .ht0 => 0x0c40006f
  | .lower _ => 0x1040006f
  | .owner _ => 0x0a00006f

private theorem code (z : Site) : CodeAt image z.start
    [0x00071863,0x000a0893,0xfe080913,z.jumpL,0xfe080893,0x000a0913,z.jumpR] := by
  cases z with
  | lower l => cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  | owner t => cases t <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem branch (z : Site) : CodeAt image z.edge [0x24620063] := by
  cases z with
  | lower l => cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  | owner t => cases t <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

variable {z : Site} {s t : MachineState} {h : Hash}

private theorem clear (pc : s.pc = z.start ∨ s.pc = z.start+4 ∨ s.pc = z.start+8 ∨
    s.pc = z.start+12 ∨ s.pc = z.start+16 ∨ s.pc = z.start+20 ∨
    s.pc = z.start+24 ∨ s.pc = z.edge) : ¬ z.cut s := by
  cases z with
  | lower l =>
    rintro (e|e) <;> rcases pc with e'|e'|e'|e'|e'|e'|e'|e' <;>
      rw [e'] at e <;> cases l <;> exact absurd e (by decide)
  | owner l =>
    rintro (e|e) <;> rcases pc with e'|e'|e'|e'|e'|e'|e'|e' <;>
      rw [e'] at e <;> cases l <;> exact absurd e (by decide)

theorem step {m : Micro} {w : BitVec 32} (no : ¬ z.cut s)
    (op : fetch image s = decodeInstruction w) (eq : (decodeInstruction w).bind classify = some m)
    (exec : m.exec s = some t) : Prefix image h z.cut s t 1 := by
  cases e : decodeInstruction w with
  | none => simp [e] at eq
  | some i =>
    rw [e] at op eq
    exact Prefix.ordinary no op ((classify_sound (m := m) (show classify i = some m from eq) s).trans exec)

private theorem last (pc : s.pc = z.edge) (root : s.getReg .x4 = s.getReg .x6) :
    Prefix image h z.cut s (s.setPC z.dest) 1 := by
  refine step (m := .branch .eq .x4 .x6 576) (clear (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (pc)))))))))
    (CodeAt.fetch_at z.branch 0 _ rfl s (by rw [pc]; exact (BitVec.add_zero _).symm)) rfl ?_
  simp only [Micro.exec,CmpOp.eval,beq_iff_eq,if_pos root,pc]
  cases z with
  | lower l => cases l <;> rfl
  | owner l => cases l <;> rfl

def placed (z : Site) (s : MachineState) (a b : Word) :=
  ((s.setReg .x17 a).setReg .x18 b).setPC z.dest

theorem left (h : Hash) {p : Word} (pc : s.pc = z.start)
    (root : s.getReg .x4 = s.getReg .x6) (partner : s.getReg .x16 = p+32)
    (side : s.getReg .x14 = 0) :
    Prefix image h z.cut s (z.placed s (s.getReg .x20) p) 5 := by
  let u := s.setPC (z.start+4)
  have first : Prefix image h z.cut s u 1 := by
    refine step (m := .branch .ne .x14 .x0 16) (clear (Or.inl pc))
      (CodeAt.fetch_at z.code 0 _ rfl s (by rw [pc]; exact (BitVec.add_zero _).symm)) rfl ?_
    simp only [Micro.exec,CmpOp.eval,show s.getReg .x0 = 0 from rfl,
      bne_iff_ne,if_neg (not_not.mpr side),pc] <;> rfl
  have sub : s.getReg .x16 + 18446744073709551584 = p := by
    rw [partner, BitVec.add_assoc]
    exact BitVec.add_zero _
  let v := (u.setReg .x17 (s.getReg .x20)).setPC (z.start+8)
  have sec : Prefix image h z.cut u v 1 := by
    refine step (m := .alu .x17 .add (.reg .x20) (.imm 0)) (clear (Or.inr (Or.inl rfl)))
      (CodeAt.fetch_at z.code 1 _ rfl u rfl) rfl ?_
    change some ((u.setReg .x17 (s.getReg .x20 + 0)).setPC (z.start+4+4)) = _
    rw [show s.getReg .x20 + 0 = s.getReg .x20 from BitVec.add_zero _,BitVec.add_assoc]
    rfl
  let w := (v.setReg .x18 p).setPC (z.start+12)
  have third : Prefix image h z.cut v w 1 := by
    refine step (m := .alu .x18 .add (.reg .x16) (.imm 18446744073709551584)) (clear (Or.inr (Or.inr (Or.inl rfl))))
      (CodeAt.fetch_at z.code 2 _ rfl v rfl) rfl ?_
    change some ((v.setReg .x18 (s.getReg .x16 + 18446744073709551584)).setPC (z.start+8+4)) = _
    rw [sub,BitVec.add_assoc]
    rfl
  have fourth : Prefix image h z.cut w (w.setPC z.edge) 1 := by
    refine step (m := .jal .x0 (z.edge - (z.start+12))) (clear (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      (CodeAt.fetch_at z.code 3 _ rfl w rfl) ?_ ?_
    · cases z with
      | lower l => cases l <;> rfl
      | owner l => cases l <;> rfl
    · change some (w.setPC ((z.start+12) + (z.edge - (z.start+12)))) = _
      rw [BitVec.add_comm (z.start+12),BitVec.sub_add_cancel]
  exact (((first.trans sec).trans third).trans fourth).trans
    (last (z := z) (s := w.setPC z.edge) rfl root)

theorem right (h : Hash) {p : Word} (pc : s.pc = z.start)
    (root : s.getReg .x4 = s.getReg .x6) (partner : s.getReg .x16 = p+32)
    (side : s.getReg .x14 ≠ 0) :
    Prefix image h z.cut s (z.placed s p (s.getReg .x20)) 5 := by
  let u := s.setPC (z.start+16)
  have first : Prefix image h z.cut s u 1 := by
    refine step (m := .branch .ne .x14 .x0 16) (clear (Or.inl pc))
      (CodeAt.fetch_at z.code 0 _ rfl s (by rw [pc]; exact (BitVec.add_zero _).symm)) rfl ?_
    simp only [Micro.exec,CmpOp.eval,show s.getReg .x0 = 0 from rfl,
      bne_iff_ne,if_pos side,pc] <;> rfl
  have sub : s.getReg .x16 + 18446744073709551584 = p := by
    rw [partner, BitVec.add_assoc]
    exact BitVec.add_zero _
  let v := (u.setReg .x17 p).setPC (z.start+20)
  have sec : Prefix image h z.cut u v 1 := by
    refine step (m := .alu .x17 .add (.reg .x16) (.imm 18446744073709551584)) (clear (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      (CodeAt.fetch_at z.code 4 _ rfl u rfl) rfl ?_
    change some ((u.setReg .x17 (s.getReg .x16 + 18446744073709551584)).setPC (z.start+16+4)) = _
    rw [sub,BitVec.add_assoc]
    rfl
  let w := (v.setReg .x18 (s.getReg .x20)).setPC (z.start+24)
  have third : Prefix image h z.cut v w 1 := by
    refine step (m := .alu .x18 .add (.reg .x20) (.imm 0)) (clear (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      (CodeAt.fetch_at z.code 5 _ rfl v rfl) rfl ?_
    change some ((v.setReg .x18 (s.getReg .x20 + 0)).setPC (z.start+20+4)) = _
    rw [show s.getReg .x20 + 0 = s.getReg .x20 from BitVec.add_zero _,BitVec.add_assoc]
    rfl
  have fourth : Prefix image h z.cut w (w.setPC z.edge) 1 := by
    refine step (m := .jal .x0 (z.edge - (z.start+24))) (clear (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      (CodeAt.fetch_at z.code 6 _ rfl w rfl) ?_ ?_
    · cases z with
      | lower l => cases l <;> rfl
      | owner l => cases l <;> rfl
    · change some (w.setPC ((z.start+24) + (z.edge - (z.start+24)))) = _
      rw [BitVec.add_comm (z.start+24),BitVec.sub_add_cancel]
  exact (((first.trans sec).trans third).trans fourth).trans
    (last (z := z) (s := w.setPC z.edge) rfl root)

end Site
end Alias29.U2752.LogHeads.Bucket
