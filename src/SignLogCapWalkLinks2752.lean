import SignLogCapMenuLinks2752
import SignLogCapWalkAdvance2752

/-! Charge the links window of SignLogCapMenuLinks2752.
See LogCapOwnerMeter2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.Menu.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Cached (Args Valid Ports ptr)
open LogCap.OwnerWalk (Leg)
open LogHeads.Bucket.Site.ChildInsert (Frozen Silent Retained CacheOK half_slot)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {s t u entry : MachineState} {g : Args} {i : Nat} {q : Hash}

theorem linkedPrice (pc : s.pc = 0x6da8) (p : Ports s) (v : Valid (Cached.args s))
    (bounds : Bounds (Cached.args s) s) (frozen : Frozen entry s) (act : (Cached.args s).owner.toNat < 2^(entry.getMem 4376).toNat) (cache : CacheOK q entry s) :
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
  obtain ⟨b,eb,hb,cb,kb,left⟩ := advancePrice pa v ba (by decide) ca fa act (sil.cache cache)
  have fb := hb.stable v (by decide)
  obtain ⟨t,et,ht,ct,kt,right⟩ := advancePrice (hb.pc.trans rfl) v (fb.bounds v ba)
    (by decide) hb.side (hb.frozen v (by decide) fa) act cb
  have data : RootSetup g s t := by
    refine ⟨ht.pc.trans rfl,ht.side.toReady,(ht.saved v (by decide)).trans
      ((hb.saved v (by decide)).trans sa),?_,?_,?_,ht.walk.trans (hb.walk.trans xa)⟩
    · rw [ht.preserve v,hb.word v (by decide),f.ptr v (by decide)]
    · rw [ht.word v (by decide),fb.ptr v (by decide),f.ptr v (by decide)]
    · intro z hz ok outside
      exact (ht.other v (by decide) z (.inl ok) outside).trans
        ((hb.other v (by decide) z (.inl ok) outside).trans (ma z hz))
  refine ⟨t,(pre.trans eb).trans et,data,ct,(sil.keep.trans kb).trans kt,
    halvesOfFlags v bounds act ct ?_⟩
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

#print axioms linkedPrice
end Alias29.U2752.Signer.Scan.Stores.Menu.Physical
