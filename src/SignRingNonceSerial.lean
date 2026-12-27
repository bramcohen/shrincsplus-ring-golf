import SignRingOpeningInputs

/-! Statement and proofs; built by the lead before landing.

The field 138 of the packing inputs is bounded by five, so its two upper limbs are zero. The ring
nonce of the attached ranges is then the quarter nonce, with no premise on the two limbs. -/
namespace Alias29.U2752.Signer.Scan.OwnerFinish
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open OwnerCodec (tip)
open Lower (Pairs)
open Reveal.Opening (Row half quarter record)
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1100000

variable {t : MachineState} {r : Nat} {ps : Pairs} {ans : BitVec 256}

theorem input_nonce_limbs :
    input r ps t ans 138 = Alias29.U2752.Verifier.Combine.limbs
      (((tip r ps t).getWord32 (quarter (tip r ps t) + 48)).zeroExtend 64)
      ((tip r ps t).getMem 0x70cf8) ((tip r ps t).getMem 0x70d00) := by
  unfold input
  rw [expected, dif_neg (by omega), OwnerCodec.replacement, if_neg (by omega), if_neg (by omega),
    if_pos rfl]
  exact Stores.OwnerOffer.Batch.Prefix.words_limbs _ _ _

theorem ring_nonce_free (h : Ranges (input r ps t ans)) :
    h.head.ringNonce.val = ((tip r ps t).getWord32 (quarter (tip r ps t) + 48)).toNat := by
  have lt : input r ps t ans 138 < 5 := h.ringNonce
  rw [input_nonce_limbs (ans := ans)] at lt
  unfold Alias29.U2752.Verifier.Combine.limbs at lt
  have m0 : ((tip r ps t).getMem 0x70cf8).toNat = 0 := by omega
  have mid : (tip r ps t).getMem 0x70cf8 = 0 :=
    BitVec.eq_of_toNat_eq (by rw [m0]; rfl)
  have h0 : ((tip r ps t).getMem 0x70d00).toNat = 0 := by omega
  have high : (tip r ps t).getMem 0x70d00 = 0 :=
    BitVec.eq_of_toNat_eq (by rw [h0]; rfl)
  exact ring_nonce_value h mid high

#print axioms input_nonce_limbs
#print axioms ring_nonce_free
end Alias29.U2752.Signer.Scan.OwnerFinish
