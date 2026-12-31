import SignLogA5TipScan2752

/-! See SignLogA5TipAppend2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Append
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.OwnerTip
open Signer (OwnerMenu OwnerTip)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

variable {s t u v : MachineState} {p lo hi : Word} {a b n k f : Nat} {im : Image}

-- Adapt the OwnerTip finish argument to an arbitrary image.
private theorem init (hc : CodeAt im p code) (pc : s.pc = atPC p 7)
    (ptr : s.getReg .x8 = w b) (al : b%8 = 0) (ok : b+32 ≤ 2^24) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = atPC p 10 ∧
      RegsPreserved [.x18] s t ∧ t.mem = (label s b).mem := by
  have mask := nextAt hc 7 (inst := .ANDI .x18 .x15 255)
    (t := s.setReg .x18 (s.getReg .x15 &&& 255#64)) pc rfl rfl rfl
  let u := (s.setReg .x18 (s.getReg .x15 &&& 255#64)).setPC (atPC p 8)
  have tag := nextAt hc 8 (s := u) rfl
    (save u .x8 .x18 24 ptr (k := 24) rfl ⟨by omega,by omega⟩) rfl rfl
  let v := (store u (b+24) (byte s)).setPC (atPC p 9)
  have clear := nextAt hc 9 (s := v) rfl
    (save v .x8 .x0 28 ptr (k := 28) rfl ⟨by omega,by omega⟩) rfl rfl
  refine ⟨_,(mask.trans tag).trans clear,rfl,?_,rfl⟩
  intro r hr
  cases r <;> first | exact absurd (by decide) hr | rfl

private theorem advance (hc : CodeAt im p code) (pc : s.pc = atPC p 21)
    (ptr : s.getReg .x8 = w b) (frame : s.getReg .x4 = w f)
    (ok : Valid (f+4)) (room : b+32 ≤ 2^24) :
    ∃ t, Steps im s (exitCost s) (exitCost s) t ∧ t.pc = dispatch s p ∧
      RegsPreserved [.x8] s t ∧ t.getReg .x8 = w (b+32) ∧
      t.mem = (store s (f+4) (b+32)).mem := by
  have move := nextAt hc 21 (inst := .ADDI .x8 .x8 32)
    (t := s.setReg .x8 (w (b+32))) pc (by
      rw [classify_sound (m := .alu .x8 .add (.reg .x8) (.imm (w 32))) rfl, Micro.exec,
        Src.eval, Src.eval, BinOp.eval,ptr,bv_ofNat_add]) rfl rfl
  let u := (s.setReg .x8 (w (b+32))).setPC (atPC p 22)
  have put := nextAt hc 22 (s := u) rfl (save u .x4 .x8 4 frame (k := 4) rfl ok) rfl rfl
  rw [show u.getReg .x8 = w (b+32) from rfl,small room] at put
  let v := (store u (f+4) (b+32)).setPC (atPC p 23)
  have branch : Steps im v 1 1 (v.setPC (if s.getReg .x7 = 0 then resumePC p else atPC p 24)) := by
    refine stepAt hc 23 (inst := .BEQ .x7 .x0 (-280)) rfl ?_ rfl rfl
    rw [classify_sound (m := .branch .eq .x7 .x0 (-280)) rfl, Micro.exec,CmpOp.eval,
      show v.pc = atPC p 23 from rfl, plus, if_congr beq_iff_eq rfl rfl,
      show atPC p 23 + (-280) = resumePC p by
        unfold atPC resumePC; rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl]
    rfl
  have kept : RegsPreserved [.x8] s v := by
    intro r hr
    cases r <;> first | exact absurd (by decide) hr | rfl
  unfold exitCost dispatch
  split
  · next h =>
    rw [if_pos h] at branch
    exact ⟨_, (move.trans put).trans branch,rfl,fun r hr => kept r hr,rfl,rfl⟩
  · next h =>
    rw [if_neg h] at branch
    let y := v.setPC (atPC p 24)
    have jump : Steps im y 1 1 (y.setPC (seekPC p)) := by
      refine stepAt hc 24 (inst := .JAL .x0 (-356)) rfl ?_ rfl rfl
      change some (y.setPC (atPC p 24 + signExtend21 (-356))) = _
      unfold atPC seekPC; rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
    exact ⟨_, ((move.trans put).trans branch).trans jump,rfl,fun r hr => kept r hr,rfl,rfl⟩

private theorem store_congr (e : t.mem = s.mem) (a v : Nat) :
    (store t a v).mem = (store s a v).mem := by
  simp only [store, MachineState.setWord32,MachineState.setMem,MachineState.getMem,e]

private theorem older (s : MachineState) (al : a%8 = 0) (ok : a+32*n+32 ≤ 2^24)
    (z : Word) (hz : z.toNat < a+32*n) :
    (label s (a+32*n)).mem z = s.mem z := by
  unfold label
  exact (mem_other _ _ ⟨by omega,by omega⟩ z (by omega)).trans
    (mem_other _ _ ⟨by omega,by omega⟩ z (by omega))

/-- From the menu return through the updated END and the branch to resume
or seek. The initial x26 is carried through if no match is found. -/
theorem finishAt (hc : CodeAt im p code) (r : Returned s p f a n) :
    ∃ t, Steps im s (cost s a n) (cost s a n) t ∧ Done s t p f a n := by
  have al := r.records
  have sep := r.apart
  have room := r.room
  have fa := r.align
  obtain ⟨u, first, begin', keep, mem⟩ := init hc r.pc r.dst (by omega) room
  have scanAt' := scanAt hc begin' ((keep _ (by decide)).trans r.start)
    ((keep _ (by decide)).trans r.dst) al room (keep _ (by decide)) (keep _ (by decide))
  have same : search u.mem (s.getReg .x15) (s.getReg .x16) a n = lookup s a n := by
    rw [mem]
    exact search_congr (fun z _ hz => older s al room z hz) (by omega)
  dsimp only at scanAt'
  rw [same] at scanAt'
  obtain ⟨v, middle, end', regs, twins, mem'⟩ := scanAt'
  have both : RegsPreserved [.x9,.x18,.x26] s v :=
    keep.trans regs (by decide) (fun _ h => h)
  obtain ⟨t, last, done, rest, dst, result⟩ :=
    advance hc end' ((both _ (by decide)).trans r.dst) ((both _ (by decide)).trans r.frame)
      ⟨by omega,by omega⟩ room
  have branch := both .x7 (by decide)
  unfold exitCost at last
  unfold dispatch at done
  rw [branch] at last done
  refine ⟨t,(first.trans middle).trans last,done,both.trans rest (by decide) (by decide),
    dst,?_,result.trans (store_congr (mem'.trans (mark_congr mem _ _)) _ _)⟩
  rw [rest _ (by decide), twins]
  cases (lookup s a n).found with
  | none => exact keep .x26 (by decide)
  | some _ => rfl

#print axioms finishAt
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Append
