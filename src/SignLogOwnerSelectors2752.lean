import SignLogOwnerLive2752
import SignLogOwnerReadCells2752

/-! The shared row metadata and linked owner path supply the opening
root and both selectors. See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.Signer.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.RingMeta (SameRows slot)
open Attached.Route (OwnerInputs)
open Reveal.Opening (Row half quarter record)
open Reveal (lowerValue)
open OwnerFinish (ReadCells winningMark)
open OwnerCodec (tip)
open PathWire (OwnerCells observed)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {s t u v : MachineState} {k : Fin 4} {r : ℕ} {a : BitVec 256}

theorem Stores.RingMeta.SameRows.move (rows : SameRows s t)
    (l : OwnerInputs s u) (right : OwnerInputs t v) : SameRows u v := by
  intro i hi j hj
  have low : (slot i).toNat < 0x18f8 := by
    rw [slot,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  rw [right _ (.inl low),l _ (.inl low)]
  exact rows i hi j hj

theorem Stores.RingMeta.SameRows.selector (rows : SameRows s t) (q : Reveal.Opening.Row) :
    t.getByte q.slot = s.getByte q.slot := by
  cases q
  · exact rows 0 (by decide) 4 (by decide)
  · exact rows 1 (by decide) 4 (by decide)

def openingTip (k : Fin 4) (r : ℕ) (s : MachineState) :=
  tip r (observed k r s) s

structure OpeningData (s t : MachineState) (a : BitVec 256) : Prop where
  halves : ∀ b, Row.half.child t (s.getReg .x17) b = Row.half.child s (s.getReg .x17) b
  quarters : ∀ b, Row.quarter.child t (half s) b = Row.quarter.child s (half s) b
  first : ∀ x, x = Row.half.sibling s (s.getReg .x17) → record t x = record s x
  second : ∀ x, x = Row.quarter.sibling s (half s) → record t x = record s x
  nonce : t.getWord32 (quarter s+48) = s.getWord32 (quarter s+48)
  marks : ∀ i, lowerValue t (winningMark a i) = lowerValue s (winningMark a i)

theorem PathWire.OwnerCells.reads (cells : OwnerCells k r s t) (rows : SameRows s t)
    (data : OpeningData (openingTip k r s) (openingTip k r t) a) :
    ReadCells (openingTip k r s) (openingTip k r t) a := by
  refine ⟨?_,fun q => rows.selector q,data.halves,data.quarters,
    data.first,data.second,data.nonce,data.marks⟩
  change OwnerPath.chosen r 0 (observed k r t) = OwnerPath.chosen r 0 (observed k r s)
  rw [cells.pairs]

#print axioms Stores.RingMeta.SameRows.move
#print axioms Stores.RingMeta.SameRows.selector
#print axioms PathWire.OwnerCells.reads
end Alias29.U2752.Signer.Scan
