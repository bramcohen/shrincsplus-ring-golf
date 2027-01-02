import SignOwnerHeapBounds
import SignLogCapChildWindow2752
import SignOwnerHeapAppend

namespace Alias29.U2752.Signer.Scan.Stores.Owner.Heap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxHeartbeats 1600000

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert renaming Layout → ChildLayout
open Alias29.U2752.SignerLog.Scan.PathWindow.OwnerPair (InstalledParent)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Lazy (frame_nat Parent AtRow siteHeight source)
open TopSeek (word loc)
variable {h : Height} {s : MachineState} {i j n r H : Nat} {L : ChildLayout H}
  {l : OwnerOffer.Tree}

theorem Bounds.window (b : Bounds h s i n) (lo : 2 ≤ i) (start : beginAt s i = L.base i)
    (limit : limitAt s i = L.slot i (L.cap i)) : L.Window s i n := by
  obtain ⟨cap,fit,lim,_⟩ := b.capacity
  rw [start,limit,Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout.slot] at lim
  refine ⟨lo,by omega,?_,?_,limit⟩
  · rw [← start,beginAt,Signer.OwnerTip.w,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  · rw [Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout.slot,← start]
    exact b.count.symm

theorem Bounds.localParent (b : Bounds h s j r) (lo : 2 ≤ j) (inner : j < h.count)
    (root : s.getReg .x6 = 0x101040) (pass : s.getReg .x7 = 0)
    (step : (word s (framePtr j) 24).toNat = n) : Parent s j n :=
  ⟨by omega,inner.trans_le (width h).2,root,pass,b.inner inner,step⟩

theorem Bounds.installedNode (b : Bounds h s i n) (lo : 2 ≤ i) (hi : i < 2*h.count)
    (ptr : s.getReg .x4 = framePtr i) (root : s.getReg .x6 = 0x101040) :
    InstalledParent s i ∧ (TopHash.start s).toNat = beginAt s i := by
  have bound := (width h).2
  have fit : i < 128 := by omega
  have addr := frame_nat fit
  refine ⟨⟨⟨lo,fit⟩,ptr,?_,root⟩,?_⟩
  · rw [LogHeads.StoreSite.parent_bridge s (by rw [ptr,addr]; omega) (by rw [ptr,addr]; omega),
      TopHash.parent,ptr]
    exact b.parent
  · rw [TopHash.start,ptr]
    rfl

theorem Bounds.backToRow (b : Bounds h s (source j n) r)
    (a : Parent s j n) (g : Hash) (pc : s.pc = loc l.seek 18)
    (ptr : s.getReg .x4 = framePtr (source j n)) :
    ∃ t, Prefix SignerLog.image g ownerStop s t 6 ∧ AtRow (siteHeight l) s t j n 0 := by
  apply a.returnLog g pc ptr
  rw [b.parent,show source j n / 2 = j by unfold source; omega]
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (ExtensionMemory)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert renaming Layout → ChildLayout
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer (Entry)
open TopSeek (word)
structure Placed {H : Nat} (L : ChildLayout H) (h : Height) (s : MachineState)
    (c : Nat → Nat) : Prop extends Inventory h s c where
  bases : ∀ i, 2 ≤ i → i < 2*h.count → beginAt s i = L.base i
  limits : ∀ i, 2 ≤ i → i < 2*h.count → limitAt s i = L.slot i (L.cap i)

variable {H i j n m d : Nat} {L : ChildLayout H} {h : Height} {s t : MachineState}
  {c c' : Nat → Nat} {p : Word}

theorem Placed.window (a : Placed L h s c) (lo : 2 ≤ i) (hi : i < 2*h.count) :
    L.Window s i (c i) :=
  (a.cells i (by omega) hi).window lo (a.bases i lo hi) (a.limits i lo hi)

theorem Placed.room (a : Placed L h s c) (lo : 2 ≤ i) (hi : i < 2*h.count)
    (lt : c i < L.cap i) : endAt s i < limitAt s i := by
  have b := a.window lo hi
  rw [endAt,limitAt,b.endEq,b.limitEq]
  unfold Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout.slot
  omega

theorem Placed.move (a : Placed L h s c) (v : Inventory h t c') (u : Update s t j d) :
    Placed L h t c' := by
  have bound := (width h).2
  refine ⟨v,?_,?_⟩
  · intro i lo hi
    rw [beginAt,u.first (by omega)]
    exact a.bases i lo hi
  · intro i lo hi
    rw [limitAt,u.field (by omega) 8 (by decide)]
    exact a.limits i lo hi

theorem Placed.cursor (a : Placed L h s c) (lo : 2 ≤ j) (hi : j < 2*h.count)
    (keep : ∀ z, z ≠ framePtr j+24 → t.getMem z = s.getMem z) :
    Placed L h t c := by
  have head := keep (framePtr j) (by simp)
  have bound := (width h).2
  apply a.move (a.toInventory.same (by omega) hi keep) (j := j) (d := 0)
  refine ⟨by omega,?_,?_,fun x _ _ _ ne => keep x ne⟩
  · rw [TopSeek.first,TopSeek.first,head]
  · rw [endAt,endAt,word,word,show alignToDword (BitVec.ofNat 64 4) = 0#64 from rfl,
      BitVec.add_zero,head,Nat.mul_zero,Nat.add_zero]

theorem Placed.appendSlot (a : Placed L h s c) (lo : 2 ≤ j) (hi : j < 2*h.count)
    (room : c j < L.cap j) (ptr : s.getReg .x4 = framePtr j) (valid : Entry p)
    (write : ExtensionMemory s t p)
    (start : TopSeek.first t (framePtr j) = TopSeek.first s (framePtr j))
    (last : endAt t j = endAt s j + 32) :
    Placed L h t (Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout.bump c j) := by
  have bound := (width h).2
  have change : Update s t j 1 :=
    ⟨by omega,start,last,fun x low high ne _ =>
      write.frames valid x (by omega) (by omega) (by rw [ptr]; exact ne)⟩
  have inc := a.toInventory.append change (by omega) hi (a.room lo hi room)
  have eq : bump c j 1 = Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout.bump c j := by
    funext r
    simp only [bump,Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout.bump]
    split <;> simp
  rw [eq] at inc
  exact a.move inc change
end

end Alias29.U2752.Signer.Scan.Stores.Owner.Heap
