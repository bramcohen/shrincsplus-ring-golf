import Uniform2752NonceTrackedHalfLinks
import SignLogA5HalfChain2752

/-! NonceTrackedSides2752. -/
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
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count (listedAt)
open Cache (Slot Paired Meta addrOf halfSlot quarterSlot halfAddr quarterAddr credit)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 2800000

variable {h : Height} {L : Finset (Slot h)} {s t u v : MachineState} {hdr : Word} {p : Place}


variable   {o : Fin h.count} {i : Fin 2} {k : Fin 25} {l r : Fin 5}

theorem completeTracked (q : Hash) {g : Hash} (tag : Chain.Header p hdr)
    (data : TrackedSide q g p o i k L s t) (cache : Paired L s t) (cold : halfSlot o i k ∉ L)
    (a : Live o.val i.val k.val hdr s) (b : Live o.val i.val k.val hdr t)
    (pcA : s.pc = pc 61) (pcB : t.pc = pc 61) (hd : degree s 0 ≤ 7)
    (hl : quarterSlot o i 0 l ∈ L) (hr : quarterSlot o i 1 r ∈ L)
    (ptsA : Linked o i k l r s) (ptsB : Linked o i k l r t)
    (nl : nonce s k.val 0 = l.val) (nr : nonce s k.val 1 = r.val) :
    ∃ u v, good q ownerStop (.leaf p) s u 254 ∧ GoodAt p g (fun z : Slot h => z ∈ insert (halfSlot o i k) L) t v 254 ∧
      Paired (insert (halfSlot o i k) L) u v ∧
      Cache.Growth q p L (insert (halfSlot o i k) L) s u ∧ u.pc = 0x6f50 ∧ v.pc = 0x6f50 ∧
      Hold o.val i.val s u ∧ Hold o.val i.val t v ∧ Linked o i k l r u ∧ Linked o i k l r v ∧
      u.getMem (half o.val i.val k.val+56) = 131 ∧ v.getMem (half o.val i.val k.val+56) = 131 := by
  have cx := quarter_cell a.ho a.hi (show 0 < 2 by decide) l.isLt
  have cy := quarter_cell a.ho a.hi (show 1 < 2 by decide) r.isLt
  obtain ⟨w,u,run,pu,hu,lu,mw,lw,rw',out⟩ := call q tag a pcA hd cx cy ptsA
  obtain ⟨z,v,run',pv,hv,lv,mz,lz,rz,out'⟩ := call g tag b pcB
    (data.degrees 0 (by decide)) cx cy ptsB
  have same : Paired L w z := cache.move
    (Cache.Keep.region _ (fun x _ _ => congrFun mw x))
    (Cache.Keep.region _ (fun x _ _ => congrFun mz x))
  have idc : KeptCopy s s := ⟨fun _ _ => rfl,fun _ _ _ => rfl⟩
  obtain ⟨eq,calls⟩ := data.link (u := w) (v := z) (l := l) (r := r)
    (Cache.Growth.stay idc (fun _ _ _ _ => rfl)) cache tag nl nr hl hr ptsA ptsB mw mz lw rw' lz rz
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
  refine ⟨u,v,run.goodPath,listedAt calls (Finset.mem_insert_self _ _) run',(same.fillAcross cold out out' eq (Cache.smallSpec _ _ _ _ _ _)
      (Cache.smallSpec _ _ _ _ _ _) md).1,?_,pu,pv,hu,hv,lu,lv,flagA,flagB⟩

  refine Cache.Growth.fresh _ (QuarterPath.copy hu.mem a.ho) kept ?_
  intro start old
  exact .inr ⟨o,i,k,l,r,hdr,s,w,u,rfl,tag,old.copy,hl,hr,nl,nr,ptsA,mw,lw,rw',out,
    fun _ _ => rfl,kept _ hl,kept _ hr⟩

#print axioms completeTracked
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.HalfPath
