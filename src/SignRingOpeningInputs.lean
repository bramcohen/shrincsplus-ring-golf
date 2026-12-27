import SignOwnerRanges
import SignRingSiblingInputs

/-! Statement and proofs; built by the lead before landing.

The two opening marks and the ring nonce are written by the opening into the packing fields 2, 3
and 138. For the signature attached to the ranges of the packing inputs, the typed marks 0 and 1
are the limb values of the half sibling and quarter sibling records of the selected opening, and
the ring nonce is the quarter nonce, the two upper limbs of its field being zero. -/
namespace Alias29.U2752.Signer.Scan.OwnerFinish
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open OwnerCodec (tip)
open Lower (Pairs)
open Reveal.Opening (Row half quarter record)
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1100000

variable {t : MachineState} {r : Nat} {ps : Pairs} {ans : BitVec 256}

theorem input_half :
    input r ps t ans 2 = Alias29.U2752.Verifier.Combine.limbs
      (record (tip r ps t) (Row.half.sibling (tip r ps t) ((tip r ps t).getReg .x17))).first
      (record (tip r ps t) (Row.half.sibling (tip r ps t) ((tip r ps t).getReg .x17))).second
      (record (tip r ps t) (Row.half.sibling (tip r ps t) ((tip r ps t).getReg .x17))).third := by
  unfold input
  rw [expected, dif_neg (by omega), OwnerCodec.replacement, if_pos rfl]
  exact Stores.OwnerOffer.Batch.Prefix.words_limbs _ _ _

theorem input_quarter :
    input r ps t ans 3 = Alias29.U2752.Verifier.Combine.limbs
      (record (tip r ps t) (Row.quarter.sibling (tip r ps t) (half (tip r ps t)))).first
      (record (tip r ps t) (Row.quarter.sibling (tip r ps t) (half (tip r ps t)))).second
      (record (tip r ps t) (Row.quarter.sibling (tip r ps t) (half (tip r ps t)))).third := by
  unfold input
  rw [expected, dif_neg (by omega), OwnerCodec.replacement, if_neg (by omega), if_pos rfl]
  exact Stores.OwnerOffer.Batch.Prefix.words_limbs _ _ _

theorem input_nonce (mid : (tip r ps t).getMem 0x70cf8 = 0) (high : (tip r ps t).getMem 0x70d00 = 0) :
    input r ps t ans 138 = ((tip r ps t).getWord32 (quarter (tip r ps t) + 48)).toNat := by
  unfold input
  rw [expected, dif_neg (by omega), OwnerCodec.replacement, if_neg (by omega), if_neg (by omega),
    if_pos rfl]
  change ((tip r ps t).getMem 0x70d00 ++ ((tip r ps t).getMem 0x70cf8 ++
    ((tip r ps t).getWord32 (quarter (tip r ps t) + 48)).zeroExtend 64)).toNat = _
  rw [mid, high, BitVec.toNat_append, BitVec.toNat_append,
    BitVec.toNat_setWidth_of_le (by decide)]
  simp

theorem half_mark_limbs (h : Ranges (input r ps t ans)) :
    (h.head.marks ⟨0, by omega⟩).val = Alias29.U2752.Verifier.Combine.limbs
      (record (tip r ps t) (Row.half.sibling (tip r ps t) ((tip r ps t).getReg .x17))).first
      (record (tip r ps t) (Row.half.sibling (tip r ps t) ((tip r ps t).getReg .x17))).second
      (record (tip r ps t) (Row.half.sibling (tip r ps t) ((tip r ps t).getReg .x17))).third :=
  input_half (ans := ans)

theorem quarter_mark_limbs (h : Ranges (input r ps t ans)) :
    (h.head.marks ⟨1, by omega⟩).val = Alias29.U2752.Verifier.Combine.limbs
      (record (tip r ps t) (Row.quarter.sibling (tip r ps t) (half (tip r ps t)))).first
      (record (tip r ps t) (Row.quarter.sibling (tip r ps t) (half (tip r ps t)))).second
      (record (tip r ps t) (Row.quarter.sibling (tip r ps t) (half (tip r ps t)))).third :=
  input_quarter (ans := ans)

theorem ring_nonce_value (h : Ranges (input r ps t ans))
    (mid : (tip r ps t).getMem 0x70cf8 = 0) (high : (tip r ps t).getMem 0x70d00 = 0) :
    h.head.ringNonce.val = ((tip r ps t).getWord32 (quarter (tip r ps t) + 48)).toNat :=
  input_nonce (ans := ans) mid high

#print axioms input_half
#print axioms input_quarter
#print axioms input_nonce
#print axioms half_mark_limbs
#print axioms quarter_mark_limbs
#print axioms ring_nonce_value
end Alias29.U2752.Signer.Scan.OwnerFinish
