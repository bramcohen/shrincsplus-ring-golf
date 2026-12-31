import SignLogRingSeek2752
import SignOwnerInventory

/-! Use only occupied records of a physical frame to match an offer.
See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.Signer.Scan.PathWire
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner (Height)
open Stores.Owner.Lazy (record)
open Stores.Owner.Heap (Inventory)
open Stores.OwnerOffer (OfferCells Entry)
open Stores.OwnerOffer.Callback (Veto)
open OwnerPath (chosen sibling top)
open Alias29.U2752.SignerLog.Scan.TargetStages (OfferBase)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

def Occupied (h : Height) (c : ℕ → ℕ) (s : MachineState) (x : Word) : Prop :=
  ∃ j i, 1 ≤ j ∧ j < 2*h.count ∧ i < c j ∧ x = record s j i

structure CommonRecords (h : Height) (c : ℕ → ℕ) (s t : MachineState) : Prop where
  label : ∀ x, Occupied h c s x → words t x = words s x
  child : ∀ x, Occupied h c s x → t.getMem (x+16) = s.getMem (x+16)

structure LivePath (h : Height) (c : ℕ → ℕ) (k : Fin 4) (r : ℕ) (s : MachineState) : Prop where
  first : Occupied h c s (s.getReg .x17)
  second : Occupied h c s (s.getReg .x18)
  down : ∀ j, j < top (owner k) → Occupied h c s (chosen r (j+1) (observed k r s))
  other : ∀ j, j ≤ top (owner k) → Occupied h c s (sibling r j (observed k r s))

variable {h : Height} {c : ℕ → ℕ} {k : Fin 4} {r : ℕ} {s t : MachineState}

theorem Occupied.entry {x : Word} (used : Occupied h c s x) (inv : Inventory h s c) :
    Entry x := by
  obtain ⟨j,i,lo,hi,live,rfl⟩ := used
  have b := inv.cells j lo hi
  have addr := (b.records le_rfl).addr live.le
  have size := b.count
  have low := b.low
  have align := b.align
  have endBound := b.size.trans b.high
  unfold Stores.Owner.Heap.beginAt at size low align
  unfold Entry
  rw [addr]
  exact ⟨by omega,by omega,by omega⟩

theorem LivePath.pair (path : LivePath h c k r s) (inv : Inventory h s c) :
    Stores.OwnerOffer.Pair (Stores.OwnerOffer.regs s) :=
  ⟨path.first.entry inv,path.second.entry inv⟩

theorem LivePath.cells (path : LivePath h c k r s) (common : CommonRecords h c s t)
    (left : t.getReg .x17 = s.getReg .x17) (right : t.getReg .x18 = s.getReg .x18) :
    OwnerCells k r s t :=
  ⟨left,right,fun j bound => common.child _ (path.down j bound),
    fun j bound => common.label _ (path.other j bound)⟩

theorem LivePath.offer (path : LivePath h c k r s) (common : CommonRecords h c s t)
    (base : OfferBase s t) (veto : Veto t ↔ Veto s) : OfferCells s t :=
  base.offer (common.label _ path.first) (common.label _ path.second) veto

#print axioms Occupied.entry
#print axioms LivePath.pair
#print axioms LivePath.cells
#print axioms LivePath.offer
end Alias29.U2752.Signer.Scan.PathWire
