import SignLogA5ReachLinks2752

/-! Charge the parent menu chain on its two live links. See A5Reach2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.HalfPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.WordMem
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Signer.MenuMiss
open Signer (MenuChain)
open Uniform2752.Digest (Place)
open Issue (ownerStop)
open Cache (Slot Paired Meta addrOf halfSlot quarterSlot halfAddr quarterAddr credit)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 2800000

variable {h : Height} {L : Finset (Slot h)} {s t u v : MachineState} {hdr : Word} {p : Place}


section Join
variable {o i k : ℕ} {x y : Word}

theorem payCall (q : Hash) (tag : Chain.Header p hdr)
    (r : Live o i k hdr s) (hp : s.pc = pc 61)
    (hd : degree s 0 ≤ 7) (cx : Cell o i x) (cy : Cell o i y) (pts : Points o i k s x y) :
    ∃ u t, Meter q p s t 254 8 16 ∧ t.pc = 0x6f50 ∧ Hold o i s t ∧
      Points o i k t x y ∧ u.mem = s.mem ∧ u.getReg .x6 = x ∧ u.getReg .x7 = y ∧
      MenuChain.Done u t hdr (half o i k) (MenuChain.spec q u hdr (parent o i) (degree s 0) 0) := by
  obtain ⟨u,run,hold,ready,l,r',mem,ret⟩ := joinRun r hp hd cx cy pts
  have pre := QuarterPath.payQuiet p q run (by rw [hp]; decide +kernel) (by rw [ready.pc]; decide)
  obtain ⟨t,post,out⟩ := Chain.paidRun q ready tag (by rw [Chain.Link,ret]; decide)
  have c := half_cell r.ho r.hi r.hk
  have link : t.getMem (links o i k) = s.getMem (links o i k) :=
    out.links.trans (congrFun mem _)
  exact ⟨u,t,Meter.trans pre post,out.pc.trans ret,
    hold.trans (after_call c ready.ports out),by rw [Points,link]; exact pts,mem,l,r',out⟩
end Join

variable   {o : Fin h.count} {i : Fin 2} {k : Fin 25} {l r : Fin 5}

theorem payComplete (q : Hash) (tag : Chain.Header p hdr)
    (data : MenuData h s t) (cache : Paired L s t) (cold : halfSlot o i k ∉ L)
    (a : Live o.val i.val k.val hdr s) (b : Live o.val i.val k.val hdr t)
    (pcA : s.pc = pc 61) (pcB : t.pc = pc 61) (hd : degree s 0 ≤ 7)
    (hl : quarterSlot o i 0 l ∈ L) (hr : quarterSlot o i 1 r ∈ L)
    (ptsA : Linked o i k l r s) (ptsB : Linked o i k l r t) :
    ∃ u v, Meter q p s u 254 8 16 ∧ Meter q p t v 254 8 16 ∧
      Paired (insert (halfSlot o i k) L) u v ∧ u.pc = 0x6f50 ∧ v.pc = 0x6f50 ∧
      Hold o.val i.val s u ∧ Hold o.val i.val t v ∧ Linked o i k l r u ∧ Linked o i k l r v ∧
      u.getMem (half o.val i.val k.val+56) = 131 ∧ v.getMem (half o.val i.val k.val+56) = 131 := by
  have cx := quarter_cell a.ho a.hi (show 0 < 2 by decide) l.isLt
  have cy := quarter_cell a.ho a.hi (show 1 < 2 by decide) r.isLt
  obtain ⟨w,u,run,pu,hu,lu,mw,lw,rw',out⟩ := payCall q tag a pcA hd cx cy ptsA
  obtain ⟨z,v,run',pv,hv,lv,mz,lz,rz,out'⟩ := payCall q tag b pcB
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
  exact ⟨u,v,run,run',(same.fill cold out out' (Cache.smallSpec _ _ _ _ _ _) md).1,pu,pv,hu,hv,lu,lv,flagA,flagB⟩

#print axioms payCall
#print axioms payComplete
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.HalfPath
