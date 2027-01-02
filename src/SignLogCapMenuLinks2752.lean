import SignLogCapMenuAdvance2752

/-! See docs/reduction/SignLogCapChildMenu2752.md, "Cache and packet". -/
namespace Alias29.U2752.Signer.Scan.Stores.Menu.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Cached (Args Valid Ports ptr)
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open LogHeads.Bucket.Site.ChildInsert (Frozen Silent Retained CacheOK half_slot)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {s t u entry : MachineState} {g : Args} {i : Nat} {q : Hash}

open LogHeads.Bucket.Site.ChildInsert (Key Certified halfValue)

def choice (g : Args) (s : MachineState) (i : Nat) := (s.getByte (g.table i)).toNat

def Halves (q : Hash) (entry s u : MachineState) (g : Args) :=
  ∀ i, i < 2 → Certified u (Cached.ptr g s i) (halfValue q entry g.owner.toNat i (choice g s i))
    (u.getMem (Cached.ptr g s i + 48)) ∧ LogHeads.Bucket.Site.ChildInsert.CacheSlot (Cached.ptr g s i) ∧
    u.getMem (Cached.ptr g s i + 56) ≠ 0

theorem halvesOfFlags (v : Valid g) (b : Bounds g s) (act : g.owner.toNat < 2^(entry.getMem 4376).toNat) (ok : CacheOK q entry u)
    (flags : ∀ i, i < 2 → u.getMem (Cached.ptr g s i+56) ≠ 0) : Halves q entry s u g := by
  intro i hi
  have live := flags i hi
  rw [selected v hi] at live ⊢
  let key := Key.halfKey ⟨_,v.owner⟩ ⟨i,hi⟩ ⟨_,b.half_index i hi⟩
  exact ⟨(ok key act live).1,key.slot,live⟩

theorem linked (pc : s.pc = 0x6da8) (p : Ports s) (v : Valid (Cached.args s))
    (bounds : Bounds (Cached.args s) s) (frozen : Frozen entry s) (act : (Cached.args s).owner.toNat < 2^(entry.getMem 4376).toNat) (cache : CacheOK q entry s) :
    ∃ u n, n ≤ 1656 ∧ Prefix SignerLog.image q ownerStop s u n ∧
      RootSetup (Cached.args s) s u ∧ CacheOK q entry u ∧ LogHeads.Bucket.Site.ChildInsert.Retained s u ∧
      Halves q entry s u (Cached.args s) := by
  let g := Cached.args s
  obtain ⟨a,r,pa,ca,sa,ma,xa⟩ := Cached.prepare_walk pc p
  have pre := SignerLog.Scan.TargetStages.Issue.Menu.Front.entry.run q r
    (by rw [pc]; decide) (by rw [pc]; decide)
  have f : Stable s a := fun z hz => ma z (by omega)
  have fa : Frozen entry a := fun z hz => (ma z (by omega)).trans (frozen z hz)
  have sil : Silent s a := Silent.outside (fun z lo _ => ma z (by omega))
  have ba := f.bounds v bounds
  obtain ⟨b,n,cn,eb,hb,cb,kb,left⟩ := advance pa v ba (by decide) ca fa act (sil.cache cache)
  have fb := hb.stable v (by decide)
  obtain ⟨t,m,cm,et,ht,ct,kt,right⟩ := advance (hb.pc.trans rfl) v (fb.bounds v ba)
    (by decide) hb.side (hb.frozen v (by decide) fa) act cb
  have data : RootSetup g s t := by
    refine ⟨ht.pc.trans rfl,ht.side.toReady,(ht.saved v (by decide)).trans
      ((hb.saved v (by decide)).trans sa),?_,?_,?_,ht.walk.trans (hb.walk.trans xa)⟩
    · rw [ht.preserve v,hb.word v (by decide),f.ptr v (by decide)]
    · rw [ht.word v (by decide),fb.ptr v (by decide),f.ptr v (by decide)]
    · intro z hz ok outside
      exact (ht.other v (by decide) z (.inl ok) outside).trans
        ((hb.other v (by decide) z (.inl ok) outside).trans (ma z hz))
  refine ⟨t,22+n+m,by omega,(pre.trans eb).trans et,data,ct,(sil.keep.trans kb).trans kt,
    halvesOfFlags v bounds act ct ?_⟩
  intro i hi
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · rw [f.ptr v (by decide)] at left
    have slot := half_slot v.owner (show 0 < 2 by decide) (bounds.half_index 0 (by decide))
    have valid : LogHeads.Bucket.Site.ChildInsert.CacheSlot (Cached.ptr g s 0) := by
      rw [selected v (by decide)]
      exact slot
    rw [kt _ valid left 56 (by decide)]
    exact left
  · rw [fb.ptr v (by decide),f.ptr v (by decide)] at right
    exact right

theorem run (pc : s.pc = 0x6da8) (p : Ports s) (v : Valid (Cached.args s))
    (bounds : Bounds (Cached.args s) s) (frozen : Frozen entry s) (act : (Cached.args s).owner.toNat < 2^(entry.getMem 4376).toNat) (cache : CacheOK q entry s) :
    ∃ u t n, n ≤ 1706 ∧ Prefix SignerLog.image q ownerStop s t n ∧
      u.pc = 0x6f60 ∧ u.getMem 4320 = entry.getMem 4320 ∧ Halves q entry s u (Cached.args s) ∧
      Returned (Cached.args s) s t ∧ Cached.Root (Cached.args s) (q (rootRequest (Cached.args s) s u)) t ∧
      t.getReg .x27 = s.getReg .x27 ∧ CacheOK q entry t ∧ LogHeads.Bucket.Site.ChildInsert.Retained s t ∧ Silent u t := by
  obtain ⟨u,n,cost,pre,ready,ok,keep,halves⟩ := linked pc p v bounds frozen act cache
  obtain ⟨t,post,out,root,divisor,mem⟩ := ready.finish v q
  have st := Silent.outside mem
  exact ⟨u,t,n+50,by omega,pre.trans post,ready.pc,(ready.position v).trans
    (frozen _ (.inl (by decide))),halves,out,root,divisor,st.cache ok,keep.trans st.keep,st⟩

#print axioms halvesOfFlags
#print axioms linked
#print axioms run
end Alias29.U2752.Signer.Scan.Stores.Menu.Physical
