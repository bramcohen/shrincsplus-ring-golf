import SignLowerTwoSource
import SignLowerTwoSlotBound
import SignLowerTwoBufferWord

/-! Statement and proofs; built by the lead before landing.

The three words of the record of the second lower chain at the selected mark of the reveal state are
the same after a buffer transfer of the HT2 mark buffer: the selected source is the reverse indexed
mark address, its slot is below 1134, and the offsets 0, 8 and 16 of the record are transferred. -/
namespace Alias29.U2752.Signer.Scan.Reveal
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false

theorem lower_two_value {s t : MachineState} (b : LowerLeaf.All.Buffer .ht2 s t) {i : Nat}
    (hi : i < 21) :
    lowerValue t (Lower.source .two s i) = lowerValue s (Lower.source .two s i) := by
  rw [lower_two_source]
  have lt := LowerLeaf.two_slot_lt hi (digit s i).toNat
  have w0 := b.mark_word lt 0#64 (by decide)
  have w8 := b.mark_word lt 8#64 (by decide)
  have w16 := b.mark_word lt 16#64 (by decide)
  rw [BitVec.add_zero] at w0
  unfold lowerValue
  rw [w0,w8,w16]

#print axioms lower_two_value
end Alias29.U2752.Signer.Scan.Reveal
