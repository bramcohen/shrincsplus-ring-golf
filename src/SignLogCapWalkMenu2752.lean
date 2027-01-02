import SignLogCapMenuAdvance2752
import SignLogCapWalkFill2752
import SignLogCapMenuLinks2752
import SignLogCapWalkRoot2752

namespace Alias29.U2752.Signer.Scan.Stores.Menu.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Cached (Args Valid ptr)
open LogCap.OwnerWalk (Leg)
open LogHeads.Bucket.Site.ChildInsert (Frozen Silent Retained CacheOK half_slot)
variable {s t u entry : MachineState} {g : Args} {i : Nat} {q : Hash}

theorem advancePrice (pc : s.pc = 0x6e00) (v : Valid g) (b : Bounds g s) (hi : i < 2)
    (c : Cached.Side g i s) (frozen : Frozen entry s) (cache : CacheOK q entry s) :
    ∃ t, Leg q s t 24 874 ∧ Advanced g i s t ∧
      CacheOK q entry t ∧ Retained s t ∧ t.getMem (ptr g s i + 56) ≠ 0 := by
  obtain ⟨a,ea,pa,ca,w,x,y,xa⟩ := Cached.side_walk pc v c hi
  have pre := SignerLog.Scan.TargetStages.Issue.Menu.Front.side.charge q ea
    (by rw [pc]; decide) (by rw [pc]; decide)
  have sa := silent v hi w
  let k := (s.getByte (g.table i)).toNat
  have hk : k < 25 := b.half_index i hi
  have addr : ptr g s i = MenuMiss.half g.owner.toNat i k := selected v hi s
  have slot := half_slot v.owner hi hk
  have flag : a.getMem (ptr g s i+56) = s.getMem (ptr g s i+56) := by
    rw [addr]; exact sa.flags _ slot
  have route : ∃ u, Leg q a u 24 855 ∧ u.pc = 0x6f50 ∧
      Cached.Side g i u ∧ MenuMiss.FrameAt g.owner.toNat i a u ∧ Cached.WalkRegs a u ∧
      CacheOK q entry u ∧ Retained a u ∧ u.getMem (ptr g s i + 56) ≠ 0 := by
    split at pa
    next cold =>
      have r : MenuMiss.Input g.owner.toNat i k a :=
        ⟨v.owner,hi,hk,ca.state,ca.radix,ca.mode,ca.owner.trans (asWord _),
          ca.src,ca.len,ca.dst,ca.base.trans (ownerBase g),ca.side,x.trans addr⟩
      have key : a.getReg .x8 = MenuMiss.w k := y.trans (MenuMiss.byte _)
      have bt := (write_stable v hi w).bounds v b
      obtain ⟨u,run,done,ok,keep⟩ := MenuMiss.fillPrice r pa key
        (bt.nonce k hk) bt.degree (frozenWrite v hi w frozen) (sa.cache cache)
        (by rw [← addr,flag,cold])
      obtain ⟨side,reg⟩ := returned ca done
      exact ⟨u,run,done.pc,side,done.precise,reg,ok,keep,by rw [addr,done.flag]; decide⟩
    next hot =>
      exact ⟨a,(Leg.refl q a).weaken (by decide) (by decide),pa,ca,fun _ _ => rfl,⟨rfl,rfl⟩,sa.cache cache,
        fun _ _ _ _ _ => rfl,fun z => hot (flag.symm.trans z)⟩
  obtain ⟨u,run,pu,cu,f,xu,ok,keep,live⟩ := route
  obtain ⟨t,et,pt,ct,m,xt⟩ := Cached.next_walk pu cu hi
  have post := SignerLog.Scan.TargetStages.Issue.Menu.Front.nextSide.charge q et
    (by rw [pu]; decide) (by rw [pu]; decide)
  have st := Silent.same m
  refine ⟨t,(pre.trans run).trans post,⟨pt,ct,⟨a,w,?_⟩,xt.trans (xu.trans xa)⟩,
    st.cache ok,(sa.keep.trans keep).trans st.keep,fun z => live ((congrFun m _).symm.trans z)⟩
  intro z hz
  exact (congrFun m z).trans (f z hz)
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Cached (Args Valid Ports ptr)
open LogCap.OwnerWalk (Leg)
open LogHeads.Bucket.Site.ChildInsert (Frozen Silent Retained CacheOK half_slot)
variable {s t u entry : MachineState} {g : Args} {i : Nat} {q : Hash}

theorem linkedPrice (pc : s.pc = 0x6da8) (p : Ports s) (v : Valid (Cached.args s))
    (bounds : Bounds (Cached.args s) s) (frozen : Frozen entry s) (cache : CacheOK q entry s) :
    ∃ u, Leg q s u 48 1770 ∧
      RootSetup (Cached.args s) s u ∧ CacheOK q entry u ∧ Retained s u ∧
      Halves q entry s u (Cached.args s) := by
  let g := Cached.args s
  obtain ⟨a,r,pa,ca,sa,ma,xa⟩ := Cached.prepare_walk pc p
  have pre := SignerLog.Scan.TargetStages.Issue.Menu.Front.entry.charge q r
    (by rw [pc]; decide) (by rw [pc]; decide)
  have f : Stable s a := fun z hz => ma z (by omega)
  have fa : Frozen entry a := fun z hz => (ma z (by omega)).trans (frozen z hz)
  have sil : Silent s a := Silent.outside (fun z lo _ => ma z (by omega))
  have ba := f.bounds v bounds
  obtain ⟨b,eb,hb,cb,kb,left⟩ := advancePrice pa v ba (by decide) ca fa (sil.cache cache)
  have fb := hb.stable v (by decide)
  obtain ⟨t,et,ht,ct,kt,right⟩ := advancePrice (hb.pc.trans rfl) v (fb.bounds v ba)
    (by decide) hb.side (hb.frozen v (by decide) fa) cb
  have data : RootSetup g s t := by
    refine ⟨ht.pc.trans rfl,ht.side.toReady,(ht.saved v (by decide)).trans
      ((hb.saved v (by decide)).trans sa),?_,?_,?_,ht.walk.trans (hb.walk.trans xa)⟩
    · rw [ht.preserve v,hb.word v (by decide),f.ptr v (by decide)]
    · rw [ht.word v (by decide),fb.ptr v (by decide),f.ptr v (by decide)]
    · intro z hz ok outside
      exact (ht.other v (by decide) z (.inl ok) outside).trans
        ((hb.other v (by decide) z (.inl ok) outside).trans (ma z hz))
  refine ⟨t,(pre.trans eb).trans et,data,ct,(sil.keep.trans kb).trans kt,
    halvesOfFlags v bounds ct ?_⟩
  intro i hi
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · rw [f.ptr v (by decide)] at left
    have slot := half_slot v.owner (show 0 < 2 by decide) (bounds.half_index 0 (by decide))
    have valid : LogHeads.Bucket.Site.ChildInsert.CacheSlot (ptr g s 0) := by
      rw [selected v (by decide)]
      exact slot
    rw [kt _ valid left 56 (by decide)]
    exact left
  · rw [fb.ptr v (by decide),f.ptr v (by decide)] at right
    exact right
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Cached (Args Valid Ports)
open LogCap.OwnerWalk (Leg)
open LogHeads.Bucket.Site.ChildInsert (Frozen Silent Retained CacheOK)
variable {s t u entry : MachineState} {g : Args} {i : Nat} {q : Hash}

theorem runPrice (pc : s.pc = 0x6da8) (p : Ports s) (v : Valid (Cached.args s))
    (bounds : Bounds (Cached.args s) s) (frozen : Frozen entry s) (cache : CacheOK q entry s) :
    ∃ u t, Leg q s t 49 1822 ∧
      u.pc = 0x6f60 ∧ u.getMem 4320 = entry.getMem 4320 ∧ Halves q entry s u (Cached.args s) ∧
      Returned (Cached.args s) s t ∧ Cached.Root (Cached.args s) (q (rootRequest (Cached.args s) s u)) t ∧
      t.getReg .x27 = s.getReg .x27 ∧ CacheOK q entry t ∧ Retained s t ∧ Silent u t := by
  obtain ⟨u,pre,ready,ok,keep,halves⟩ := linkedPrice pc p v bounds frozen cache
  obtain ⟨t,post,out,root,divisor,mem⟩ := ready.finish v q
  have st := Silent.outside mem
  exact ⟨u,t,pre.trans (ready.charge v post),ready.pc,(ready.position v).trans
    (frozen _ (.inl (by decide))),halves,out,root,divisor,st.cache ok,keep.trans st.keep,st⟩
end

end Alias29.U2752.Signer.Scan.Stores.Menu.Physical
