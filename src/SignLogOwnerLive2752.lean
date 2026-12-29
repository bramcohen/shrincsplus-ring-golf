import SignLogRingSeek2752
import SignOwnerLazyRow

/-! Use only occupied records of a physical frame to match an offer.
See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.Signer.Scan.PathWire
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner.Lazy (Records record)
open Stores.OwnerOffer (OfferCells)
open Stores.OwnerOffer.Callback (Veto)
open OwnerPath (chosen sibling top)
open Alias29.U2752.SignerLog.Scan.TargetStages (OfferBase)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

def Occupied (s : MachineState) (x : Word) : Prop :=
  ∃ j i, j < 128 ∧ Records s j (i+1) ∧ x = record s j i

structure CommonRecords (s t : MachineState) : Prop where
  label : ∀ x, Occupied s x → words t x = words s x
  child : ∀ x, Occupied s x → t.getMem (x+16) = s.getMem (x+16)

structure LivePath (k : Fin 4) (r : ℕ) (s : MachineState) : Prop where
  first : Occupied s (s.getReg .x17)
  second : Occupied s (s.getReg .x18)
  down : ∀ j, j < top (owner k) → Occupied s (chosen r (j+1) (observed k r s))
  other : ∀ j, j ≤ top (owner k) → Occupied s (sibling r j (observed k r s))

variable {k : Fin 4} {r : ℕ} {s t : MachineState}

theorem LivePath.cells (path : LivePath k r s) (common : CommonRecords s t)
    (left : t.getReg .x17 = s.getReg .x17) (right : t.getReg .x18 = s.getReg .x18) :
    OwnerCells k r s t :=
  ⟨left,right,fun j bound => common.child _ (path.down j bound),
    fun j bound => common.label _ (path.other j bound)⟩

theorem LivePath.offer (path : LivePath k r s) (common : CommonRecords s t)
    (base : OfferBase s t) (veto : Veto t ↔ Veto s) : OfferCells s t :=
  base.offer (common.label _ path.first) (common.label _ path.second) veto

#print axioms LivePath.cells
#print axioms LivePath.offer
end Alias29.U2752.Signer.Scan.PathWire
