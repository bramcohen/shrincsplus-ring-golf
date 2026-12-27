import SignOwnerRanges
import SignOwnerSources
import SignRingSiblingInputs

/-! Statement and proofs; built by the lead before landing.

For the signature attached to the ranges of the packing inputs, the typed mark `46+j` (the packing
field `48+j`) is the limb value of the three words of the winning bank record, in the limb form
the verifier reads back (`Combine.limbs`). The winning record is the bank entry whose index added
to the decoded digit is 53. -/
namespace Alias29.U2752.Signer.Scan.OwnerFinish
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open OwnerCodec (tip)
open Lower (Pairs)
open Reveal (lowerValue)
open Stores.OwnerOffer.Callback (decoded)
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1100000

variable {t : MachineState} {r : Nat} {ps : Pairs} {ans : BitVec 256}

theorem input_winning (j : Fin 21) :
    input r ps t ans (48 + j.val) =
      (OwnerCodec.bytes (lowerValue (tip r ps t) (winningMark ans j))).toNat := by
  have hi : 48 ≤ 48 + j.val ∧ 48 + j.val < 69 := by omega
  have hj : (⟨48 + j.val - 48, by omega⟩ : Fin 21) = j := Fin.ext (Nat.add_sub_cancel_left ..)
  unfold input expected
  rw [dif_pos hi]
  simp only [Option.getD_some]
  rw [hj]

theorem winning_mark_limbs (h : Ranges (input r ps t ans)) (j : Fin 21) :
    (h.head.marks ⟨46 + j.val, by omega⟩).val =
        Alias29.U2752.Verifier.Combine.limbs (lowerValue (tip r ps t) (winningMark ans j)).first
          (lowerValue (tip r ps t) (winningMark ans j)).second
          (lowerValue (tip r ps t) (winningMark ans j)).third ∧
      ∃ d : Fin 54, d.val + decoded ans j = 53 ∧ winningMark ans j = bank j d := by
  refine ⟨?_, winningMark_bank ans j⟩
  have e : (h.head.marks ⟨46 + j.val, by omega⟩).val = input r ps t ans (48 + j.val) := by
    show input r ps t ans (2 + (46 + j.val)) = _
    rw [show 2 + (46 + j.val) = 48 + j.val by omega]
  rw [e, input_winning j]
  exact Stores.OwnerOffer.Batch.Prefix.words_limbs _ _ _

#print axioms input_winning
#print axioms winning_mark_limbs
end Alias29.U2752.Signer.Scan.OwnerFinish
