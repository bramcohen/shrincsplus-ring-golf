import SignLogCapChildSteps2752
import SignLogCapPickBank2752

/-! See docs/reduction/SignLogCapResident2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores.OwnerOffer (Tree Entry)
open Signer.Scan.PathWire (owner profile)
open Signer.Scan.OwnerPath (top)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.Digest (Place)
open TopSeek (loc Span)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

def Resident (l : Tree) (p : Place) (s : MachineState) (b : Bool) (xs : List RowLabel) :=
  ∃ base ps ends, Append.pointer s ((Site.owner l).childFrame b + 8) = base ∧
    Bank (.owner l) s base (rowTag 0) ps ends xs ∧
    ∀ i, ∀ q ∈ ps i, EntryTree s (top (Signer.Scan.PathWire.owner (profile p))) q

variable {l : Tree} {p : Place} {s t : MachineState} {b : Bool} {j : Nat}
    {xs : List RowLabel} {y : RowLabel}

theorem Resident.move (a : Resident l p s b xs) (endAt : Boundary (.owner l) s t)
    (fixed : Fixed s t) : Resident l p t b xs := by
  obtain ⟨base,ps,ends,head,bank,trees⟩ := a
  refine ⟨base,ps,ends,?_,bank.move endAt.high,fun i q hq => fixed.tree (trees i q hq)⟩
  unfold Append.pointer at head ⊢
  rw [WordMem.getWord32_eq,endAt.keep _ (by unfold Site.safe; cases l <;> cases b <;> decide) (by cases l <;> cases b <;> decide)]
  rw [WordMem.getWord32_eq] at head
  exact head

theorem Resident.scan (a : Resident l p (raised s) (!b) xs)
    (pick : Pick (.owner l) (raised s) b j) (limit : j < 12250)
    (pc : s.pc = loc (Site.owner l).seek 18) (child : s.getReg .x4 = (Site.owner l).childFrame b)
    (current : EntryTree (raised s) (top (Signer.Scan.PathWire.owner (profile p)))
      ((Site.owner l).itemPtr (raised s) b j))
    (data : Record (raised s) ((Site.owner l).itemPtr (raised s) b j) y)
    (label : Append.pointer (raised s) ((Site.owner l).itemPtr (raised s) b j + 24) =
      BitVec.ofNat 64 (rowTag 0 y).val) :
    ∃ ps d, Fresh (.owner l) s b y ps d (group (rowTag 0) (rowTag 0 y) xs) ∧
      EntryTree (raised s) (top (Signer.Scan.PathWire.owner (profile p))) (source (raised s)) ∧
      ∀ q ∈ ps, EntryTree (raised s) (top (Signer.Scan.PathWire.owner (profile p))) q := by
  obtain ⟨base,ps,ends,head,bank,trees⟩ := a
  have valid := current.basic.1
  have span : Span ((Site.owner l).itemPtr (raised s) b j) 32 :=
    ⟨valid.2.2,valid.2.1.trans (by decide)⟩
  refine ⟨_,_,pick.fromBank limit pc child valid.1 span data bank head label,?_,trees _⟩
  rw [pick.current limit]
  exact current

end Alias29.U2752.LogHeads.Bucket.Site
