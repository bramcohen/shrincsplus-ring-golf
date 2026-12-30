import SignLogA5Attempts2752
import SignOwnerHitKeep

/-! Keep the paired inventory and the actual remaining chain across a callback.
See SignLogA5RootReload2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Reload
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Stores.Owner.Heap (PairedInventory width)
open Stores.Owner.Heap.Seek (HeapKept)
open Stores.Owner.Lazy (record)
open Stores.Owner.LogRows (record_link)
open Stores.OwnerOffer (Tree Outside)
open Stores.OwnerOffer.Callback (Done Away)
open PathWire (Occupied words)
open Alias29.U2752.LogHeads.Append (Chain pointer)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

variable {s t u v : MachineState} {d : Height} {c : ℕ → ℕ} {x q : Word}
  {xs : List Word} {l : Tree} {a : BitVec 256}

theorem callbackHeap (done : Done l s t a) : HeapKept s t := by
  intro z hz
  refine done.frame _ ⟨.inr (by omega),.inr (by omega),.inr (by omega),?_⟩ ?_
  all_goals rintro rfl; exact absurd hz (by decide)

theorem keepLink (f : HeapKept s t) (hi : 0x104000 ≤ x.toNat) : pointer t x = pointer s x := by
  have al : 0x101000 ≤ (alignToDword x).toNat := by rw [alignToDword_toNat]; omega
  rw [pointer,pointer,WordMem.getWord32_eq,WordMem.getWord32_eq,f _ al]

theorem keepChain (f : HeapKept s t) (chain : Chain s x xs q) (hi : 0x104000 ≤ x.toNat)
    (used : ∀ p ∈ xs, Stores.OwnerOffer.Entry p) : Chain t x xs q := by
  induction chain with
  | nil valid zero => exact .nil valid ((keepLink f hi).trans zero)
  | @cons x p q ys valid read node tail ih =>
    exact .cons valid ((keepLink f hi).trans read) node
      (ih (record_link (used p (by simp))).1 (fun y hy => used y (by simp [hy])))

theorem keepOccupied (f : HeapKept s t) : Occupied d c t x ↔ Occupied d c s x := by
  have size := (width d).2
  constructor
  · rintro ⟨j,i,lo,hi,lt,addr⟩
    rw [record,f.first (show j < 128 by omega)] at addr
    exact ⟨j,i,lo,hi,lt,addr⟩
  · rintro ⟨j,i,lo,hi,lt,addr⟩
    refine ⟨j,i,lo,hi,lt,?_⟩
    rw [record,f.first (show j < 128 by omega)]
    exact addr

theorem keepInventory (l : HeapKept s u) (r : HeapKept t v)
    (inv : PairedInventory d c s t) : PairedInventory d c u v := by
  have size := (width d).2
  refine ⟨l.inventory inv.left,r.inventory inv.right,?_,?_,?_⟩
  · intro i lo hi
    rw [l.first (show i < 128 by omega),r.first (show i < 128 by omega),inv.starts i lo hi]
  · intro p live
    have old := (keepOccupied l).mp live
    obtain ⟨lo,hi,_⟩ := old.entry inv.left
    have off : (8 : Word).toNat = 8 := rfl
    have bound : 0x101000 ≤ (p+8).toNat := by rw [BitVec.toNat_add_of_lt (by omega)]; omega
    rw [words,words,l p (by omega),r p (by omega),l _ bound,r _ bound]
    exact inv.live.label _ old
  · intro p live
    have old := (keepOccupied l).mp live
    obtain ⟨lo,hi,_⟩ := old.entry inv.left
    have off : (16 : Word).toNat = 16 := rfl
    have bound : 0x101000 ≤ (p+16).toNat := by rw [BitVec.toNat_add_of_lt (by omega)]; omega
    rw [l _ bound,r _ bound]
    exact inv.live.child _ old

theorem cursorStore (e : Stores.OwnerOffer.Entry x)
    (store : u.mem = (s.setWord32 0x10105c ((x+28).truncate 32)).mem) (f : HeapKept u t) :
    TopSeek.word t 0x101040 28 = x+28 ∧
    TopSeek.word t 0x101040 24 = TopSeek.word s 0x101040 24 := by
  let w := (x+28).truncate 32
  have saved (p : Word) (hp : 0x101000 ≤ (alignToDword p).toNat) :
      t.getWord32 p = (s.setWord32 0x10105c w).getWord32 p := by
    rw [WordMem.getWord32_eq,WordMem.getWord32_eq,f _ hp,
      show u.getMem (alignToDword p) = (s.setWord32 0x10105c w).getMem (alignToDword p)
        from congrFun store _]
  constructor
  · rw [TopSeek.word_eq_getWord32 (by decide)]
    change (t.getWord32 0x10105c).zeroExtend 64 = _
    rw [saved _ (by decide),WordMem.getWord32_setWord32_same]
    apply BitVec.eq_of_toNat_eq
    unfold w
    rw [BitVec.truncate_eq_setWidth,BitVec.zeroExtend,
      BitVec.toNat_setWidth_of_le (by decide),BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (record_link e).2]
  · rw [TopSeek.word_eq_getWord32 (by decide),TopSeek.word_eq_getWord32 (by decide)]
    change (t.getWord32 0x101058).zeroExtend 64 = (s.getWord32 0x101058).zeroExtend 64
    rw [saved _ (by decide),WordMem.getWord32_setWord32_ne _ _ _ _ (by decide) (by decide) (by decide)]

#print axioms callbackHeap
#print axioms keepLink
#print axioms keepChain
#print axioms keepOccupied
#print axioms keepInventory
#print axioms cursorStore
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Reload
