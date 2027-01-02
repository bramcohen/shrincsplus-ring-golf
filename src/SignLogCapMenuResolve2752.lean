import SignMenuMiss2752
import SignLogCapMenuSilent2752
import SignLogCapMenuFrozen2752
import SignLogCapMenuDescend2752
import SignLogCapMenuFront2752

namespace Alias29.U2752.Signer.MenuMiss
set_option maxRecDepth 15000
set_option maxHeartbeats 1400000

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.WordMem
variable {s t : MachineState} {o i k j n : Nat} {hdr : Word}

private def testNonce (j : Nat) := if j = 0 then check0.res else check1.res
private def markNonce (j : Nat) := if j = 0 then mark0.res else mark1.res
private def launchNonce (j : Nat) := if j = 0 then launch0.res else launch1.res

theorem probeNonce (r : Quarter o i k j n hdr s) (hp : s.pc = pc (18+26*j)) :
    ∃ t, Steps image s 2 2 t ∧
      t.pc = (if s.getMem (quarter o i j n + 56) = 0 then pc (20+26*j) else pc (35+26*j)) ∧
      Quarter o i k j n hdr t ∧ Hold o i s t ∧ t.mem = s.mem := by
  let t := (testNonce j).toState s
  have hj := r.hj
  have a : Steps image s 2 2 t := by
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

theorem saveNonce (r : Quarter o i k j n hdr s) (hp : s.pc = pc (20+26*j)) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = pc (21+26*j) ∧ Quarter o i k j n hdr t ∧
      Hold o i s t ∧ t.getMem (links o i k) = s.getMem (links o i k) ∧
      extractWord32 (t.getMem (quarter o i j n + w 48)) 0 = (w n).truncate 32 ∧
      ∀ z : Word, z ≠ quarter o i j n + 48 → t.getMem z = s.getMem z := by
  let t := (markNonce j).toState s
  have hj := r.hj
  have a : Steps image s 1 1 t := by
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

  · intro z hz
    rw [write,if_neg (show z ≠ quarter o i j n + w 48 from hz)]

theorem launchRows (r : Quarter o i k j n hdr s) (hp : s.pc = pc (21+26*j))
    (hd : degree s 1 ≤ 7) :
    ∃ t, Steps image s 14 14 t ∧ MenuChain.Ready t hdr (serial o i j) (degree s 1) n
      (quarter o i j n) ∧ t.getReg .x1 = pc (35+26*j) ∧ Hold o i s t ∧ t.mem = s.mem ∧
      t.getReg .x6 = row o i j ∧ t.getReg .x7 = row o i j + w 32 := by
  let t := (launchNonce j).toState s
  have hj := r.hj
  have a : Steps image s 14 14 t := by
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
    simp only [MenuChain.Span,row,w,BitVec.toNat_ofNat]
    omega
  · rw [right]
    simp only [MenuChain.Span,row,w,BitVec.toNat_add,BitVec.toNat_ofNat]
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
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open SignerLog.Scan.TargetStages.Issue.Menu.Front (first second firstCall secondCall)
open LogHeads.Bucket.Site.ChildInsert (Key CacheOK Frozen Silent Retained quarter_slot half_slot)
variable {s t entry : MachineState} {o i k j n : Nat} {q : Hash}

private theorem probePrefix (q : Hash) (hj : j < 2) (hp : s.pc = pc (18+26*j))
    (run : Steps image s 2 2 t) : Prefix SignerLog.image q ownerStop s t 2 := by
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · exact first.run q run (by rw [hp]; decide) (by rw [hp]; decide)
  · exact second.run q run (by rw [hp]; decide) (by rw [hp]; decide)

private theorem launchPrefix (q : Hash) (hj : j < 2) (hp : s.pc = pc (20+26*j))
    (run : Steps image s 15 15 t) : Prefix SignerLog.image q ownerStop s t 15 := by
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · exact firstCall.run q run (by rw [hp]; decide) (by rw [hp]; decide)
  · exact secondCall.run q run (by rw [hp]; decide) (by rw [hp]; decide)

theorem resolvePrefix (r : Quarter o i k j n (header entry) s)
    (hp : s.pc = pc (18+26*j)) (hd : degree entry 1 ≤ 7)
    (frozen : Frozen entry s) (cache : CacheOK q entry s) :
    ∃ t b, b ≤ 260 ∧ Prefix SignerLog.image q ownerStop s t b ∧
      t.pc = pc (35+26*j) ∧ Hold o i s t ∧ CacheOK q entry t ∧ Retained s t ∧
      t.getMem (links o i k) = s.getMem (links o i k) ∧
      t.getMem (half o i k+56) = s.getMem (half o i k+56) ∧
      t.getMem (quarter o i j n + 56) ≠ 0 := by
  obtain ⟨a,ea,pa,ra,ha,ma⟩ := probeNonce r hp
  have pre := probePrefix q r.hj hp ea
  have sa := Silent.same ma
  split at pa
  next miss =>
    obtain ⟨b,eb,pb,rb,hb,mb,saved,write⟩ := saveNonce ra pa
    have slot := quarter_slot r.ho r.hi r.hj r.hn
    have sb := Silent.link slot ((congrFun ma _).trans miss) write
    have fb := frozen.move (ha.trans hb).mem.frame r.ho
    obtain ⟨c,ec,ready,ret,hc,mc,left,right⟩ :=
      launchRows rb pb (by rw [fb.degree_eq]; exact hd)
    have sc := (sa.trans sb).trans (Silent.same mc)
    rw [fb.degree_eq] at ready
    obtain ⟨v,seg,out⟩ := MenuChain.prefixRun q ready
    have h := after_call r.cell ready.ports out
    let key := Key.quarterKey ⟨o,r.ho⟩ ⟨i,r.hi⟩ ⟨j,r.hj⟩ ⟨n,r.hn⟩
    have cold : ¬ key.live c := fun nz => nz ((sc.flags _ slot).trans miss)
    have link : key.linked entry c := by
      change extractWord32 (c.getMem (quarter o i j n + w 48)) 0 = _
      rw [MachineState.getMem,mc]
      exact saved
    have eq : MenuChain.spec q c (header entry) (serial o i j) (degree entry 1) n =
        key.value q entry := by
      have fc := fb.move hc.mem.frame r.ho
      have rows := fc.rows r.ho r.hi r.hj
      unfold MenuChain.spec
      rw [left,right,rows.1,show w 32 = (32 : Word) from rfl,rows.2]
      rfl
    rw [eq] at out
    obtain ⟨ok,flag,keep⟩ := (sc.cache cache).fill cold link out
    have call := launchPrefix q r.hj pa (eb.trans ec)
    refine ⟨v,260,le_rfl,(pre.trans call).trans seg,out.pc.trans ret,
      ((ha.trans hb).trans hc).trans h,ok,sc.keep.trans keep,?_,?_,flag⟩
    · have apart : (quarter o i j n).toNat+64 ≤ (links o i k).toNat :=
        separate r.ho r.hi r.hk r.hj r.hn
      have lo := r.cell.span.2
      rw [out.frame (links o i k) (Or.inr (by omega)) (Or.inr apart)]
      exact (congrFun mc _).trans (mb.trans (congrFun ma _))
    · have apart := separate r.ho r.hi r.hk r.hj r.hn
      have room := (half_cell r.ho r.hi r.hk).span.1.2
      have lo := r.cell.span.2
      have a48 : (w 48).toNat = 48 := rfl
      have a56 : (56 : Word).toNat = 56 := rfl
      rw [BitVec.toNat_add_of_lt (by omega)] at apart
      rw [out.frame _ (Or.inr (by rw [BitVec.toNat_add_of_lt (by omega)]; omega))
        (Or.inr (by rw [BitVec.toNat_add_of_lt (by omega)]; omega))]
      exact sc.flags _ (half_slot r.ho r.hi r.hk)
  next hit =>
    exact ⟨a,2,by decide,pre,pa,ha,sa.cache cache,sa.keep,congrFun ma _,congrFun ma _,
      fun eq => hit ((congrFun ma _).symm.trans eq)⟩
end

end Alias29.U2752.Signer.MenuMiss
