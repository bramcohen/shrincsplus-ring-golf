import SignLogCapWalkLeaf2752
import SignLogCapWalkTwin2752
import SignOwnerHeapMenu

/-! The leaf operation consumes one menu ticket, including any scan
that changes an older flag. See LogCapOwnerMeter2752.md. -/
namespace Alias29.U2752.LogCap.OwnerWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores.Owner
open Signer.Scan.Stores.Owner.LogRows (childLayout remaining physicalEntry frameNumber tipParams)
open Signer.Scan.Stores.OwnerOffer (Tree)
open LogHeads.Bucket.Site (ChildReady)
open LogHeads.Bucket.Site.ChildInsert (CacheOK Frozen Retained)
open LogHeads.Bucket.Site.ChildInsert.Layout (bump)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {h : Height} {s t entry : MachineState} {c : Nat → Nat} {j : Nat} {l : Tree} {q : Hash}

theorem Store.leaf (a : Store h s c) (leaf : h.count ≤ j) (hi : j < 2*h.count)
    (pc : s.pc = TopSeek.loc l.seek 65) (ptr : s.getReg .x4 = framePtr j)
    (room : c j < (childLayout h).cap j) (ready : ChildReady s)
    (fr : Frozen entry s) (cache : CacheOK q entry s) (tab : Signer.Scan.Stores.Menu.Table entry)
    (degree : ∀ k < 2, Signer.MenuMiss.degree entry k ≤ 7)
    (depthWord : entry.getMem 4376 = h.value) :
    ∃ u t, Leg q s t 49 (7*c j+1838) ∧
      Signer.OwnerMenu.Result q s u t (TopSeek.loc l.seek 65) (frameNumber j)
        ((childLayout h).base j) (c j) ∧
      CacheOK q entry t ∧ Frozen entry t ∧ Retained s t ∧
      Heap.Update s t j 1 ∧ Store h t (bump c j) := by
  have count : 2 ≤ h.count := by cases h <;> decide
  have size := (Heap.width h).2
  have small : j < 128 := by omega
  have lo : 2 ≤ j := by omega
  have e := physicalEntry a leaf hi pc ptr room ready fr tab degree
  have act : (Signer.OwnerMenu.args s (frameNumber j) ((childLayout h).base j) (c j)).owner.toNat <
      2^(entry.getMem 4376).toNat := by
    have b := a.placed.cells j (by omega) hi
    change (Signer.OwnerTip.w (Signer.OwnerTip.read s (frameNumber j+40))).toNat < _
    rw [LogRows.readFrame s j 40 small,(b.leaf leaf).2,Signer.OwnerTip.small (by omega),depthWord]
    change j - h.count < h.count
    omega
  obtain ⟨u,t,leg,r,ct,ft,keep,next⟩ := a.slots.tip lo room (tipParams leaf hi).1
    (by unfold frameNumber; omega) e fr act cache
  have update := Heap.menu_update small e r
  exact ⟨u,t,leg,r,ct,ft,keep,update,a.save lo hi room update next⟩

#print axioms Store.leaf
end Alias29.U2752.LogCap.OwnerWalk
