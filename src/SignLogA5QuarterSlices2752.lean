import SignLogA5CacheReads2752

/-! Strengthen the old quarter slices with exact store frames and launch operands.
See SignLogA5Quarter2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.QuarterPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.WordMem
open Signer.MenuMiss
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {s t u : MachineState} {o i k j n : ℕ} {hdr : Word}

private def test (j : Nat) := if j = 0 then check0.res else check1.res
private def mark (j : Nat) := if j = 0 then mark0.res else mark1.res
private def launch (j : Nat) := if j = 0 then launch0.res else launch1.res

theorem probe (r : Quarter o i k j n hdr s) (hp : s.pc = pc (18+26*j)) :
    ∃ t, Steps Signer.image s 2 2 t ∧
      t.pc = (if s.getMem (quarter o i j n + 56) = 0 then pc (20+26*j) else pc (35+26*j)) ∧
      Quarter o i k j n hdr t ∧ Hold o i s t ∧ t.mem = s.mem := by
  let t := (test j).toState s
  have hj := r.hj
  have a : Steps Signer.image s 2 2 t := by
    obtain rfl | rfl : j=0 ∨ j=1 := by omega
    · exact symRun_sound check0 (here 18 2 (by decide)) s hp (by
        change accessValid (s.getReg .x22 + 56#64) 8 = true
        rw [r.dstQ]
        exact r.cell.valid _ _ (by decide) (by decide) (by decide))
    · exact symRun_sound check1 (here 44 2 (by decide)) s hp (by
        change accessValid (s.getReg .x22 + 56#64) 8 = true
        rw [r.dstQ]
        exact r.cell.valid _ _ (by decide) (by decide) (by decide))
  have hold : Hold o i s t := by
    obtain rfl | rfl : j=0 ∨ j=1 := by omega
    · exact ⟨SymState.regsPreserved (st:=check0.res.st) rfl _ _,fun _ _ => rfl,rfl,rfl⟩
    · exact ⟨SymState.regsPreserved (st:=check1.res.st) rfl _ _,fun _ _ => rfl,rfl,rfl⟩
  refine ⟨_,a,?_,⟨r.toLive.keep hold,?_,?_,?_,hj,r.hn⟩,hold,?_⟩
  · have p : t.pc = if !(s.getMem (s.getReg .x22 + 56) == 0) then pc (35+26*j)
        else pc (20+26*j) := by
      obtain rfl | rfl : j=0 ∨ j=1 := by omega
      all_goals rfl
    rw [p,r.dstQ]
    simp only [Bool.not_eq_true',beq_eq_false_iff_ne,ite_not]
  all_goals
    obtain rfl | rfl : j=0 ∨ j=1 := by omega
    all_goals first | exact r.pos | exact r.dstQ | exact r.key | rfl

theorem save (r : Quarter o i k j n hdr s) (hp : s.pc = pc (20+26*j)) :
    ∃ t, Steps Signer.image s 1 1 t ∧ t.pc = pc (21+26*j) ∧ Quarter o i k j n hdr t ∧
      Hold o i s t ∧ t.getMem (links o i k) = s.getMem (links o i k) ∧
      extractWord32 (t.getMem (quarter o i j n + w 48)) 0 = (w n).truncate 32 ∧
      ∀ x, x ≠ quarter o i j n + 48 → t.getMem x = s.getMem x := by
  let t := (mark j).toState s
  have hj := r.hj
  have a : Steps Signer.image s 1 1 t := by
    obtain rfl | rfl : j=0 ∨ j=1 := by omega
    · exact symRun_sound mark0 (here 20 1 (by decide)) s hp (by
        simp only [Result.obligs,mark0.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,r.dstQ,
          r.cell.aligned,true_and]
        exact r.cell.valid _ _ (by decide) (by decide) (by decide))
    · exact symRun_sound mark1 (here 46 1 (by decide)) s hp (by
        simp only [Result.obligs,mark1.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,r.dstQ,
          r.cell.aligned,true_and]
        exact r.cell.valid _ _ (by decide) (by decide) (by decide))
  have write (x : Word) : t.getMem x = if x = quarter o i j n+w 48 then
      replaceWord32 (s.getMem x) 0 ((w n).truncate 32) else s.getMem x := by
    rw [← r.dstQ,← r.key]
    have eq : t.getMem x = if x = s.getReg .x22 + w 48 then
        replaceWord32 (s.getMem (s.getReg .x22 + w 48)) 0 ((s.getReg .x24).truncate 32)
        else s.getMem x := by
      obtain rfl | rfl : j=0 ∨ j=1 := by omega
      all_goals rfl
    rw [eq]
    split
    · next h => rw [h]
    · rfl
  have h : Hold o i s t := by
    refine changed r.cell (f:=fun x => replaceWord32 x 0 ((w n).truncate 32)) ?_ write
    obtain rfl | rfl : j=0 ∨ j=1 := by omega
    · exact SymState.regsPreserved (st:=mark0.res.st) rfl _ _
    · exact SymState.regsPreserved (st:=mark1.res.st) rfl _ _
  refine ⟨_,a,?_,⟨r.toLive.keep h,?_,?_,?_,hj,r.hn⟩,h,?_,?_,?_⟩
  · obtain rfl | rfl : j=0 ∨ j=1 := by omega
    all_goals rfl
  · obtain rfl | rfl : j=0 ∨ j=1 := by omega
    all_goals exact r.pos
  · obtain rfl | rfl : j=0 ∨ j=1 := by omega
    all_goals exact r.dstQ
  · obtain rfl | rfl : j=0 ∨ j=1 := by omega
    all_goals exact r.key
  · rw [write,if_neg]
    have apart : (quarter o i j n).toNat + 64 ≤ (links o i k).toNat :=
      separate r.ho r.hi r.hk r.hj r.hn
    intro e
    rw [e,BitVec.toNat_add,show (w 48).toNat = 48 by rfl] at apart
    omega
  · rw [write,if_pos rfl]
    exact (extractWord32_replaceWord32_same _ _).1

  · intro x ne
    rw [write,if_neg ne]

theorem launchQuarter (r : Quarter o i k j n hdr s) (hp : s.pc = pc (21+26*j))
    (hd : degree s 1 ≤ 7) :
    ∃ t, Steps Signer.image s 14 14 t ∧ Alias29.U2752.Signer.MenuChain.Ready t hdr (serial o i j) (degree s 1) n
      (quarter o i j n) ∧ t.getReg .x1 = pc (35+26*j) ∧ Hold o i s t ∧ t.mem = s.mem ∧
      t.getReg .x6 = row o i j ∧ t.getReg .x7 = row o i j + w 32 := by
  let t := (launch j).toState s
  have hj := r.hj
  have a : Steps Signer.image s 14 14 t := by
    obtain rfl | rfl : j=0 ∨ j=1 := by omega
    · exact symRun_sound launch0 (here 21 14 (by decide)) s hp (by
        simp only [Result.obligs,launch0.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,r.state]
        decide)
    · exact symRun_sound launch1 (here 47 14 (by decide)) s hp (by
        simp only [Result.obligs,launch1.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,r.state]
        decide)
  have hold : Hold o i s t := by
    obtain rfl | rfl : j=0 ∨ j=1 := by omega
    · exact ⟨SymState.regsPreserved (st:=launch0.res.st) rfl _ _,fun _ _ => rfl,rfl,rfl⟩
    · exact ⟨SymState.regsPreserved (st:=launch1.res.st) rfl _ _,fun _ _ => rfl,rfl,rfl⟩
  have z : (s.getReg .x9 <<< (2:Nat)) + s.getReg .x4 = w (4*o+2*i+j) := by
    rw [r.owner,r.pos,shl,add,show o*2^2+(2*i+j) = 4*o+2*i+j by omega]
  have left : t.getReg .x6 = row o i j := by
    have e : t.getReg .x6 = (((s.getReg .x9 <<< (2:Nat)) + s.getReg .x4) <<< (6:Nat))
        + w 0x44000 := by
      obtain rfl | rfl : j=0 ∨ j=1 := by omega
      all_goals rfl
    rw [e,z,shl,add,row,show (4*o+2*i+j)*2^6 + 0x44000 = 0x44000+64*(4*o+2*i+j) by omega]
  have right : t.getReg .x7 = row o i j + w 32 := by
    have e : t.getReg .x7 = (((s.getReg .x9 <<< (2:Nat)) + s.getReg .x4) <<< (6:Nat))
        + w 0x44020 := by
      obtain rfl | rfl : j=0 ∨ j=1 := by omega
      all_goals rfl
    rw [e,z,shl,add,row,add,show (4*o+2*i+j)*2^6 + 0x44020 = 0x44000+64*(4*o+2*i+j)+32 by omega]
  have ho := r.ho
  have hi := r.hi
  refine ⟨_,a,⟨?_,?_,(r.toLive.keep hold).ports,?_,?_,r.cell.span.1,r.cell.span.2,
    ?_,?_,?_,?_,hd,?_⟩,?_,hold,?_,left,right⟩
  · obtain rfl | rfl : j=0 ∨ j=1 := by omega
    all_goals rfl
  · obtain rfl | rfl : j=0 ∨ j=1 := by omega
    · exact show (pc 35).toNat % 2 = 0 by decide
    · exact show (pc 61).toNat % 2 = 0 by decide
  · rw [left]
    simp only [Alias29.U2752.Signer.MenuChain.Span,row,w,BitVec.toNat_ofNat]
    omega
  · rw [right]
    simp only [Alias29.U2752.Signer.MenuChain.Span,row,w,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · obtain rfl | rfl : j=0 ∨ j=1 := by omega
    all_goals exact r.dstQ
  · have e : t.getReg .x4 = (((s.getReg .x9 <<< (2:Nat)) + s.getReg .x4) <<< (14:Nat))
        + w (2^26+256) := by
      obtain rfl | rfl : j=0 ∨ j=1 := by omega
      all_goals rfl
    rw [e,z,shl,add,serial]
    rfl
  · unfold serial; omega
  · obtain rfl | rfl : j=0 ∨ j=1 := by omega
    all_goals exact degreeLoad r.state 1
  · have e : t.getReg .x24 = s.getReg .x24 <<< (32:Nat) := by
      obtain rfl | rfl : j=0 ∨ j=1 := by omega
      all_goals rfl
    rw [e,r.key,shl]
    rfl
  · obtain rfl | rfl : j=0 ∨ j=1 := by omega
    all_goals rfl
  · obtain rfl | rfl : j=0 ∨ j=1 := by omega
    all_goals rfl


theorem indexFrame (r : Live o i k hdr s) (hj : j < 2)
    (z : Word) (ne : z ≠ links o i k) : ((update j).toState s).getMem z = s.getMem z := by
  have off : z ≠ s.getReg .x31 + w 48 := by rw [r.ptr]; exact ne
  have rule : ((update j).toState s).getMem z = if z = s.getReg .x31 + w 48 then
      replaceWord32 (s.getMem (s.getReg .x31 + w 48)) j
        ((((update j).toState s).getReg .x22).truncate 32) else s.getMem z := by
    obtain rfl|rfl : j = 0 ∨ j = 1 := by omega
    all_goals rfl
  rw [rule,if_neg off]

#print axioms probe
#print axioms save
#print axioms launchQuarter
#print axioms indexFrame
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.QuarterPath
