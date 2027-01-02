import ReaderOwnerQuarterPair2752
import SignLogA5HalfLinks2752
import SignLogA5HalfChain2752
import SignLogA5Half2752

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.HalfPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.WordMem
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Signer.MenuMiss
open Uniform2752.Digest (Place)
open Issue (ownerStop)
open Cache (Slot Paired Meta addrOf halfSlot quarterSlot halfAddr quarterAddr credit)
set_option autoImplicit false

set_option maxHeartbeats 2800000
set_option maxRecDepth 26000

section
variable {h : Height} {L : Finset (Slot h)} {s t u v : MachineState} {hdr : Word} {p : Place}
  {o : Fin h.count} {i : Fin 2} {k : Fin 25} {l r : Fin 5}

private theorem packed {w : MachineState}
    (a : QuarterPath.Returned o.val i.val k.val 0 l.val s w)
    (b : QuarterPath.Returned o.val i.val k.val 1 r.val w t) : Linked o i k l r t := by
  rw [Linked,Points,b.link,a.link]
  exact ⟨(extractWord32_replaceWord32_other _ _).2.trans (extractWord32_replaceWord32_same _ _).1,
    (extractWord32_replaceWord32_same _ _).2⟩

theorem linkBothBorn (q : Hash) (tag : Chain.Header p hdr)
    (data : MenuData h s t) (cache : Paired L s t) (cold : halfSlot o i k ∉ L)
    (a : Live o.val i.val k.val hdr s) (b : Live o.val i.val k.val hdr t)
    (pcA : s.pc = pc 9) (pcB : t.pc = pc 9)
    (kl : nonce s k.val 0 = l.val) (kr : nonce s k.val 1 = r.val) (hd : degree s 1 ≤ 7) :
    ∃ u v len M, good q ownerStop (.leaf p) s u len ∧ good q ownerStop (.leaf p) t v len ∧
      Paired M u v ∧ Cache.Growth q p L M s u ∧ L ⊆ M ∧ quarterSlot o i 0 l ∈ M ∧ quarterSlot o i 1 r ∈ M ∧
      halfSlot o i k ∉ M ∧ len + credit M ≤ 52 + credit L ∧
      u.pc = pc 61 ∧ v.pc = pc 61 ∧ Hold o.val i.val s u ∧ Hold o.val i.val t v ∧
      Linked o i k l r u ∧ Linked o i k l r v := by
  obtain ⟨x,y,n,N,one,two,mid,g1,sub,live,still,price,leftA,leftB⟩ :=
    QuarterPath.pairedBorn (j := 0) (n := l) q tag data cache cold a b pcA pcB kl hd
  have next := QuarterPath.heldData data a.ho leftA.hold leftB.hold
  have rightKey : nonce x k.val 1 = r.val :=
    (leftA.hold.mem.nonce_eq a.ho a.hk (by decide)).trans kr
  obtain ⟨u,v,m,M,three,four,last,g2,more,right,free,cost,rightA,rightB⟩ :=
    QuarterPath.pairedBorn (j := 1) (n := r) q tag next mid still (a.keep leftA.hold)
      (b.keep leftB.hold) leftA.next leftB.next rightKey
      (by rw [leftA.hold.mem.degree_eq]; exact hd)
  exact ⟨u,v,n+m,M,goodTrans _ _ _ _ _ _ _ _ one three,goodTrans _ _ _ _ _ _ _ _ two four,
    last,g1.trans g2,fun _ hx => more (sub hx),more live,right,free,by omega,rightA.next,rightB.next,
    leftA.hold.trans rightA.hold,leftB.hold.trans rightB.hold,
    packed (o := o) (i := i) (k := k) (l := l) (r := r) leftA rightA,
    packed (o := o) (i := i) (k := k) (l := l) (r := r) leftB rightB⟩
end

section
variable {h : Height} {L : Finset (Slot h)} {s t u v : MachineState} {hdr : Word} {p : Place}


variable   {o : Fin h.count} {i : Fin 2} {k : Fin 25} {l r : Fin 5}

theorem completeBorn (q : Hash) (tag : Chain.Header p hdr)
    (data : MenuData h s t) (cache : Paired L s t) (cold : halfSlot o i k ∉ L)
    (a : Live o.val i.val k.val hdr s) (b : Live o.val i.val k.val hdr t)
    (pcA : s.pc = pc 61) (pcB : t.pc = pc 61) (hd : degree s 0 ≤ 7)
    (hl : quarterSlot o i 0 l ∈ L) (hr : quarterSlot o i 1 r ∈ L)
    (ptsA : Linked o i k l r s) (ptsB : Linked o i k l r t) :
    ∃ u v, good q ownerStop (.leaf p) s u 254 ∧ good q ownerStop (.leaf p) t v 254 ∧
      Paired (insert (halfSlot o i k) L) u v ∧
      Cache.Growth q p L (insert (halfSlot o i k) L) s u ∧ u.pc = 0x6f50 ∧ v.pc = 0x6f50 ∧
      Hold o.val i.val s u ∧ Hold o.val i.val t v ∧ Linked o i k l r u ∧ Linked o i k l r v ∧
      u.getMem (half o.val i.val k.val+56) = 131 ∧ v.getMem (half o.val i.val k.val+56) = 131 := by
  have cx := quarter_cell a.ho a.hi (show 0 < 2 by decide) l.isLt
  have cy := quarter_cell a.ho a.hi (show 1 < 2 by decide) r.isLt
  obtain ⟨w,u,run,pu,hu,lu,mw,lw,rw',out⟩ := call q tag a pcA hd cx cy ptsA
  obtain ⟨z,v,run',pv,hv,lv,mz,lz,rz,out'⟩ := call q tag b pcB
    (by rw [data.degrees 0 (by decide)]; exact hd) cx cy ptsB
  have same : Paired L w z := cache.move
    (Cache.Keep.region _ (fun x _ _ => congrFun mw x))
    (Cache.Keep.region _ (fun x _ _ => congrFun mz x))
  have ll := (same.live _ hl).root
  have rr := (same.live _ hr).root
  rw [quarterAddr] at ll rr
  have eq := Chain.sameSpec (s := w) (t := z) q hdr (parent o.val i.val) (degree s 0) 0
    (by rw [lw,lz]; exact ll) (by rw [rw',rz]; exact rr)
  rw [data.degrees 0 (by decide),eq] at out'
  have flagA := out.flag
  have flagB := out'.flag
  rw [← halfAddr o i k] at out out'
  have md : Meta L (halfSlot o i k) (w.getMem (addrOf (halfSlot o i k)+48))
      (z.getMem (addrOf (halfSlot o i k)+48)) := by
    rw [halfAddr,show w.getMem (half o.val i.val k.val+48) =
      s.getMem (half o.val i.val k.val+48) from congrFun mw _,
      show z.getMem (half o.val i.val k.val+48) = t.getMem (half o.val i.val k.val+48) from congrFun mz _]
    exact linkMeta ptsA ptsB hl hr
  have pre := Cache.Keep.region L (s := s) (t := w) (fun x _ _ => congrFun mw x)
  have post := Cache.otherSlots cold out
  have kept : ∀ y ∈ L, Cache.Unchanged s u y :=
    fun y hy => Cache.joinCell (pre.body y hy) (post y hy)
  refine ⟨u,v,run,run',(same.fill cold out out' (Cache.smallSpec _ _ _ _ _ _) md).1,?_,pu,pv,hu,hv,lu,lv,flagA,flagB⟩

  refine Cache.Growth.fresh _ (QuarterPath.copy hu.mem a.ho) kept ?_
  intro start old
  exact .inr ⟨o,i,k,l,r,hdr,s,w,u,rfl,tag,old.copy,hl,hr,ptsA,mw,lw,rw',out,
    fun _ _ => rfl,kept _ hl,kept _ hr⟩
end

variable {h : Height} {L : Finset (Slot h)} {s t u v : MachineState} {hdr : Word} {p : Place}
  {o : Fin h.count} {i : Fin 2} {k : Fin 25} {l r : Fin 5}

private theorem finishedHalf {a b c : ℕ} (first : Begin a b c s t)
    (holds : Hold a b t u) (last : u.pc = 0x6f50)
    (points : Points a b c u (left s a b c) (right s a b c))
    (flag : u.getMem (half a b c+56) = 131) : Filled a b c s u := by
  have m := first.frame.trans holds.mem
  refine ⟨last,?_,m.frame,m,holds.head.trans first.live.head,holds.pad.trans first.live.pad,points,flag⟩
  intro z hz
  exact (holds.reg z (fun h => hz (List.mem_cons_of_mem _ h))).trans (first.regs z hz)

theorem fillBothBorn (q : Hash) (data : MenuData h s t) (cache : Paired L s t)
    (cold : halfSlot o i k ∉ L) (a : Input o.val i.val k.val s) (b : Input o.val i.val k.val t)
    (pcA : s.pc = 0x6e30) (pcB : t.pc = 0x6e30)
    (keyA : s.getReg .x8 = w k.val) (keyB : t.getReg .x8 = w k.val)
    (localA : OfferAt p s) (localB : OfferAt p t)
    (hn : ∀ j < 2, nonce s k.val j < 5) (hd : ∀ j < 2, degree s j ≤ 7) :
    ∃ u v len M, good q ownerStop (.leaf p) s u len ∧ good q ownerStop (.leaf p) t v len ∧
      Paired M u v ∧ Cache.Growth q p L M s u ∧ L ⊆ M ∧ halfSlot o i k ∈ M ∧ len + credit M ≤ 72 + credit L ∧
      Filled o.val i.val k.val s u ∧ Filled o.val i.val k.val t v := by
  obtain ⟨x,pre,A⟩ := beginRun q p pcA a keyA
  obtain ⟨y,pre',B⟩ := beginRun q p pcB b keyB
  have stage := cache.move (A.cache L) (B.cache L)
  have same := data.move (QuarterPath.copy A.frame a.ho) (QuarterPath.copy B.frame b.ho)
  have tag := Chain.header localA
  have equal : header t = header s := BitVec.eq_of_toNat_eq ((Chain.header localB).trans tag.symm)
  have rb := B.live
  rw [equal] at rb
  let m : Fin 5 := ⟨nonce s k.val 0,hn 0 (by decide)⟩
  let n : Fin 5 := ⟨nonce s k.val 1,hn 1 (by decide)⟩
  obtain ⟨c,d,len,N,one,two,mid,g1,sub,hl,hr,free,cost,pcC,pcD,hc,he,lc,ld⟩ :=
    linkBothBorn (l := m) (r := n) q tag same stage cold A.live rb A.pcAt B.pcAt
      (A.frame.nonce_eq a.ho a.hk (by decide)) (A.frame.nonce_eq a.ho a.hk (by decide))
      (by rw [A.frame.degree_eq]; exact hd 1 (by decide))
  have next := QuarterPath.heldData same a.ho hc he
  obtain ⟨u,v,post,post',cert,g2,pu,pv,hu,hv,lu,lv,fu,fv⟩ :=
    completeBorn q tag next mid free (A.live.keep hc) (rb.keep he) pcC pcD
      (by rw [hc.mem.degree_eq,A.frame.degree_eq]; exact hd 0 (by decide)) hl hr lc ld
  have g0 : Cache.Growth q p L L s x :=
    Cache.Growth.stay (QuarterPath.copy A.frame a.ho) (A.cache L).body
  have price := Cache.consume free
  refine ⟨u,v,9+len+254,insert (halfSlot o i k) N,
    goodTrans _ _ _ _ _ _ _ _ (goodTrans _ _ _ _ _ _ _ _ pre one) post,
    goodTrans _ _ _ _ _ _ _ _ (goodTrans _ _ _ _ _ _ _ _ pre' two) post',
    cert,(g0.trans g1).trans g2,fun _ hx => Finset.mem_insert.mpr (.inr (sub hx)),Finset.mem_insert_self _ _,by omega,
    finishedHalf A (hc.trans hu) pu lu fu,finishedHalf B (he.trans hv) pv ?_ fv⟩
  rw [left,right,commonNonce data.high k.isLt (show 0 < 2 by decide),
    commonNonce data.high k.isLt (show 1 < 2 by decide)]
  exact lv

end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.HalfPath
