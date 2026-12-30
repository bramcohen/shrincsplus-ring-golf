import SignOwnerHeapAppend
import SignLogCapChildInventory2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "Storage and the tip case". -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.Heap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (ExtensionMemory)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert renaming Layout → ChildLayout
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer (Entry)
open TopSeek (word)
open Lazy (frame_nat)
set_option autoImplicit false
set_option maxHeartbeats 1600000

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

end Alias29.U2752.Signer.Scan.Stores.Owner.Heap
