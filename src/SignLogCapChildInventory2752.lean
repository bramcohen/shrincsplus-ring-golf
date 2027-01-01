import SignOwnerHeapBounds
import SignLogCapChildWindow2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "Storage and the tip case". -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.Heap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert renaming Layout → ChildLayout
open Alias29.U2752.SignerLog.Scan.PathWindow.OwnerPair (InstalledParent)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Lazy (frame_nat Parent Row AtRow siteHeight source)
open TopSeek (word loc)
set_option autoImplicit false
set_option maxHeartbeats 1500000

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

end Alias29.U2752.Signer.Scan.Stores.Owner.Heap
