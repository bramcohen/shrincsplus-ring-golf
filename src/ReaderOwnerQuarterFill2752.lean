import ReaderOwnerGrowth2752
import SignLogA5QuarterFill2752

/-! See ReaderOwnerCache2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.QuarterPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Signer.MenuMiss
open Uniform2752.Digest (Place)
open Issue (ownerStop)
open Cache (Slot Paired Meta addrOf halfSlot quarterSlot halfAddr quarterAddr credit)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

variable {h : Height} {L : Finset (Slot h)} {s t u v : MachineState} {hdr : Word}
  {o : Fin h.count} {i j : Fin 2} {k : Fin 25} {n : Fin 5}

private theorem meta (l : Arm o.val i.val k.val j.val n.val hdr s u)
    (r : Arm o.val i.val k.val j.val n.val hdr t v) :
    Meta L (quarterSlot o i j n) (u.getMem (addrOf (quarterSlot o i j n)+48))
      (v.getMem (addrOf (quarterSlot o i j n)+48)) := by
  have lt : (quarterSlot o i j n).2.val < 20 := by simp only [quarterSlot]; omega
  constructor
  · intro _
    rw [quarterAddr,l.low,r.low]
    refine ⟨rfl,?_⟩
    rw [w,BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
    omega
  · intro ge
    omega

private theorem fillBorn (q : Hash) {p : Place} (tag : Chain.Header p hdr)
    (data : MenuData h s t) (cache : Paired L s t) (cold : quarterSlot o i j n ∉ L)
    (left : Quarter o.val i.val k.val j.val n.val hdr s)
    (right : Quarter o.val i.val k.val j.val n.val hdr t)
    (l : Arm o.val i.val k.val j.val n.val hdr s u)
    (r : Arm o.val i.val k.val j.val n.val hdr t v) :
    ∃ a b, good q ownerStop (.leaf p) u a 243 ∧ good q ownerStop (.leaf p) v b 243 ∧
      Paired (insert (quarterSlot o i j n) L) a b ∧
      Cache.Growth q p L (insert (quarterSlot o i j n) L) s a ∧
      a.pc = pc (35+26*j.val) ∧ b.pc = pc (35+26*j.val) ∧
      Hold o.val i.val s a ∧ Hold o.val i.val t b ∧
      a.getMem (links o.val i.val k.val) = s.getMem (links o.val i.val k.val) ∧
      b.getMem (links o.val i.val k.val) = t.getMem (links o.val i.val k.val) := by
  have stage := cache.move
    (Cache.Keep.coldStore (t := u) cold (by rw [quarterAddr]; exact l.away))
    (Cache.Keep.coldStore (t := v) cold (by rw [quarterAddr]; exact r.away))
  have same := heldData data left.ho l.hold r.hold
  obtain ⟨xl,xr⟩ := same.loads o.isLt i.isLt j.isLt
  have eq := Chain.sameSpec (s := u) (t := v) q hdr (serial o.val i.val j.val) (degree s 1) n.val
    (by rw [l.left,r.left]; exact xl) (by rw [l.right,r.right]; exact xr)
  obtain ⟨a,pathA,outA⟩ := Chain.run q l.ready tag (l.dryLink j.isLt)
  obtain ⟨b,pathB,outB⟩ := Chain.runListed q r.ready tag (r.dryLink j.isLt)
  obtain ⟨pa,ha,ma⟩ := l.finish left outA
  obtain ⟨pb,hb,mb⟩ := r.finish right outB
  rw [data.degrees 1 (by decide),eq] at outB
  rw [← quarterAddr o i j n] at outA outB
  have cert := stage.fill cold outA outB (Cache.smallSpec _ _ _ _ _ _) (meta l r)
  have pre := Cache.Keep.coldStore (t := u) cold (by rw [quarterAddr]; exact l.away)
  have post := Cache.otherSlots cold outA
  refine ⟨a,b,pathA,pathB.goodPath,cert.1,?_,pa,pb,ha,hb,ma,mb⟩
  refine Cache.Growth.fresh _ (copy ha.mem left.ho)
    (fun y hy => Cache.joinCell (pre.body y hy) (post y hy)) ?_
  intro start old
  exact .inl ⟨o,i,j,n,k.val,hdr,s,u,a,rfl,tag,old.copy,l,outA,fun _ _ => rfl⟩

theorem coldRunBorn (q : Hash) {p : Place} (tag : Chain.Header p hdr)
    (data : MenuData h s t) (cache : Paired L s t) (cold : quarterSlot o i j n ∉ L)
    (left : Quarter o.val i.val k.val j.val n.val hdr s)
    (right : Quarter o.val i.val k.val j.val n.val hdr t)
    (lp : s.pc = pc (20+26*j.val)) (rp : t.pc = pc (20+26*j.val)) (hd : degree s 1 ≤ 7) :
    ∃ a b, good q ownerStop (.leaf p) s a 258 ∧ good q ownerStop (.leaf p) t b 258 ∧
      Paired (insert (quarterSlot o i j n) L) a b ∧
      Cache.Growth q p L (insert (quarterSlot o i j n) L) s a ∧
      a.pc = pc (35+26*j.val) ∧ b.pc = pc (35+26*j.val) ∧
      Hold o.val i.val s a ∧ Hold o.val i.val t b ∧
      a.getMem (links o.val i.val k.val) = s.getMem (links o.val i.val k.val) ∧
      b.getMem (links o.val i.val k.val) = t.getMem (links o.val i.val k.val) := by
  obtain ⟨u,pre,l⟩ := arm q p left lp hd
  obtain ⟨v,pre',r⟩ := arm q p right rp (by rw [data.degrees 1 (by decide)]; exact hd)
  obtain ⟨a,b,post,post',rest⟩ := fillBorn q tag data cache cold left right l r
  exact ⟨a,b,goodTrans _ _ _ _ _ _ _ _ pre.goodPath post,goodTrans _ _ _ _ _ _ _ _ pre'.goodPath post',rest⟩

#print axioms fillBorn
#print axioms coldRunBorn
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.QuarterPath
