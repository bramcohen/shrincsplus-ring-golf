import SignLogA5HalfLinks2752

/-! See SignLogA5Half2752.md. -/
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
set_option maxRecDepth 26000
set_option maxHeartbeats 2800000

variable {h : Height} {L : Finset (Slot h)} {s t u v : MachineState} {hdr : Word} {p : Place}


section Join
variable {o i k : ℕ} {x y : Word}

theorem joinRun (r : Live o i k hdr s) (hp : s.pc = pc 61)
    (hd : degree s 0 ≤ 7) (cx : Cell o i x) (cy : Cell o i y) (p : Points o i k s x y) :
    ∃ u, Steps Signer.image s 11 11 u ∧ Hold o i s u ∧
      Alias29.U2752.Signer.MenuChain.Ready u hdr (parent o i) (degree s 0) 0 (half o i k) ∧
      u.getReg .x6 = x ∧ u.getReg .x7 = y ∧ u.mem = s.mem ∧ u.getReg .x1 = 0x6f50 := by
  have c := half_cell r.ho r.hi r.hk
  have a := symRun_sound Signer.MenuMiss.join (here 61 11 (by decide)) s hp (by
    simp only [Result.obligs,Signer.MenuMiss.join.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,r.state,r.ptr,c.aligned,
      true_and]
    repeat' first | apply And.intro | exact c.valid _ _ (by decide) (by decide) (by decide) | decide)
  let u := Signer.MenuMiss.join.res.toState s
  have hold : Hold o i s u := ⟨SymState.regsPreserved rfl _ _,fun _ _ => rfl,rfl,rfl⟩
  have left : u.getReg .x6 = x := by
    change (extractWord32 (s.getMem (s.getReg .x31+w 48)) 0).zeroExtend 64 = _
    rw [r.ptr,← show links o i k = half o i k + w 48 from rfl,p.1,cx.load32]
  have right : u.getReg .x7 = y := by
    change (extractWord32 (s.getMem (s.getReg .x31+w 48)) 1).zeroExtend 64 = _
    rw [r.ptr,← show links o i k = half o i k + w 48 from rfl,p.2,cy.load32]
  have ready : Alias29.U2752.Signer.MenuChain.Ready u hdr (parent o i) (degree s 0) 0 (half o i k) := by
    refine ⟨rfl,(show (0x6f50 : Word).toNat % 2 = 0 by decide),(r.keep hold).ports,?_,?_,c.span.1,c.span.2,r.ptr,?_,?_,
      degreeLoad r.state 0,hd,rfl⟩
    · rw [left]
      exact ⟨cx.aligned,by have := cx.span.1.2; omega⟩
    · rw [right]
      exact ⟨cy.aligned,by have := cy.span.1.2; omega⟩
    · change (s.getReg .x9 <<< (15:Nat)) + (s.getReg .x21 <<< (14:Nat)) + w 256 =
        w (parent o i)
      rw [r.owner,r.side,shl,shl,add,add,parent]
    · have := r.ho
      have := r.hi
      unfold parent
      omega
  exact ⟨u,a,hold,ready,left,right,rfl,rfl⟩

theorem call (q : Hash) (tag : Chain.Header p hdr)
    (r : Live o i k hdr s) (hp : s.pc = pc 61)
    (hd : degree s 0 ≤ 7) (cx : Cell o i x) (cy : Cell o i y) (pts : Points o i k s x y) :
    ∃ u t, Chain.Listed p q s t 254 (Chain.requests q u hdr (parent o i) 0) ∧ t.pc = 0x6f50 ∧ Hold o i s t ∧
      Points o i k t x y ∧ u.mem = s.mem ∧ u.getReg .x6 = x ∧ u.getReg .x7 = y ∧
      Alias29.U2752.Signer.MenuChain.Done u t hdr (half o i k) (Alias29.U2752.Signer.MenuChain.spec q u hdr (parent o i) (degree s 0) 0) := by
  obtain ⟨u,run,hold,ready,l,r',mem,ret⟩ := joinRun r hp hd cx cy pts
  have pre := QuarterPath.quiet p q run (by rw [hp]; decide +kernel) (by rw [ready.pc]; decide)
  obtain ⟨t,post,out⟩ := Chain.runListed q ready tag (by rw [Chain.Link,ret]; decide)
  have c := half_cell r.ho r.hi r.hk
  have link : t.getMem (links o i k) = s.getMem (links o i k) :=
    out.links.trans (congrFun mem _)
  exact ⟨u,t,pre.trans post,out.pc.trans ret,
    hold.trans (after_call c ready.ports out),by rw [Points,link]; exact pts,mem,l,r',out⟩
end Join

variable   {o : Fin h.count} {i : Fin 2} {k : Fin 25} {l r : Fin 5}

theorem complete (q : Hash) (tag : Chain.Header p hdr)
    (data : MenuData h s t) (cache : Paired L s t) (cold : halfSlot o i k ∉ L)
    (a : Live o.val i.val k.val hdr s) (b : Live o.val i.val k.val hdr t)
    (pcA : s.pc = pc 61) (pcB : t.pc = pc 61) (hd : degree s 0 ≤ 7)
    (hl : quarterSlot o i 0 l ∈ L) (hr : quarterSlot o i 1 r ∈ L)
    (ptsA : Linked o i k l r s) (ptsB : Linked o i k l r t) :
    ∃ u v, good q ownerStop (.leaf p) s u 254 ∧ good q ownerStop (.leaf p) t v 254 ∧
      Paired (insert (halfSlot o i k) L) u v ∧ u.pc = 0x6f50 ∧ v.pc = 0x6f50 ∧
      Hold o.val i.val s u ∧ Hold o.val i.val t v ∧ Linked o i k l r u ∧ Linked o i k l r v ∧
      u.getMem (half o.val i.val k.val+56) = 131 ∧ v.getMem (half o.val i.val k.val+56) = 131 := by
  have cx := quarter_cell a.ho a.hi (show 0 < 2 by decide) l.isLt
  have cy := quarter_cell a.ho a.hi (show 1 < 2 by decide) r.isLt
  obtain ⟨w,u,run,pu,hu,lu,mw,lw,rw',out⟩ := call q tag a pcA hd cx cy ptsA
  obtain ⟨z,v,run',pv,hv,lv,mz,lz,rz,out'⟩ := call q tag b pcB
    (data.degrees 0 (by decide)) cx cy ptsB
  have same : Paired L w z := cache.move
    (Cache.Keep.region _ (fun x _ _ => congrFun mw x))
    (Cache.Keep.region _ (fun x _ _ => congrFun mz x))
  have ll := (same.live _ hl).root
  have rr := (same.live _ hr).root
  rw [quarterAddr] at ll rr
  have eq := Chain.sameRoot (s := w) (t := z) q hdr (parent o.val i.val) (degree s 0) (degree t 0) 0
    (by rw [lw,lz]; exact ll) (by rw [rw',rz]; exact rr)
  have flagA := out.flag
  have flagB := out'.flag
  rw [← halfAddr o i k] at out out'
  have md : Meta L (halfSlot o i k) (w.getMem (addrOf (halfSlot o i k)+48))
      (z.getMem (addrOf (halfSlot o i k)+48)) := by
    rw [halfAddr,show w.getMem (half o.val i.val k.val+48) =
      s.getMem (half o.val i.val k.val+48) from congrFun mw _,
      show z.getMem (half o.val i.val k.val+48) = t.getMem (half o.val i.val k.val+48) from congrFun mz _]
    exact linkMeta ptsA ptsB hl hr
  exact ⟨u,v,run.goodPath,run'.goodPath,(same.fillAcross cold out out' eq (Cache.smallSpec _ _ _ _ _ _)
      (Cache.smallSpec _ _ _ _ _ _) md).1,pu,pv,hu,hv,lu,lv,flagA,flagB⟩

#print axioms joinRun
#print axioms call
#print axioms complete
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.HalfPath
