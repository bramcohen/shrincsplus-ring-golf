import SignHeadReveals
import SignOwnerPrefixFields
import SignOwnerRanges
import SignRingSiblingInputs

/-! Statement and proofs; built by the lead before landing.

The packing fields 69 to 133 hold the 65 marks revealed by the three lower trees. For the
signature attached to the ranges of the packing inputs, each of them is the limb value of the three
words of the revealed record, in the limb form the verifier reads back (`Combine.limbs`): the
typed mark `f-2` for the fields up to 132, and `lastTip` for the field 133. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752
open Uniform2752.Digest (Place)
open PathWire (Prior)
open Lower (Pairs)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1300000

variable {d s t : MachineState} {p : Place} {pr : Prior p d s} {r : Nat} {ps : Pairs}
  {ans : BitVec 256}

private theorem field_range (l : Layer) {j : Nat} (hj : j < count l) :
    69 ≤ fieldOf l + j ∧ fieldOf l + j < 134 := by
  cases l <;> simp only [fieldOf, count] at hj ⊢ <;> omega

theorem input_revealed (keep : Stores.OwnerOffer.Batch.Retains s t) (w : HeadTrail pr)
    (l : Layer) {j : Nat} (hj : j < count l) :
    OwnerFinish.input r ps t ans (fieldOf l + j) =
      Alias29.U2752.Verifier.Combine.limbs (markValue l (pr.first (lower l)) j).first
        (markValue l (pr.first (lower l)) j).second
        (markValue l (pr.first (lower l)) j).third := by
  have b := field_range l hj
  have un : ¬Stores.OwnerOffer.Batch.Prefix.Replaced (fieldOf l + j) := by
    unfold Stores.OwnerOffer.Batch.Prefix.Replaced
    omega
  rw [Stores.OwnerOffer.Batch.Prefix.fixed_input keep r ps ans (fieldOf l + j)
    (by omega) un, triple_mark w l hj]
  exact Stores.OwnerOffer.Batch.Prefix.words_limbs _ _ _

theorem revealed_mark_limbs (keep : Stores.OwnerOffer.Batch.Retains s t) (w : HeadTrail pr)
    (h : OwnerFinish.Ranges (OwnerFinish.input r ps t ans)) (l : Layer) {j : Nat}
    (hj : j < count l) (hm : fieldOf l + j < 133) :
    (h.head.marks ⟨fieldOf l + j - 2, by have := field_range l hj; omega⟩).val =
      Alias29.U2752.Verifier.Combine.limbs (markValue l (pr.first (lower l)) j).first
        (markValue l (pr.first (lower l)) j).second
        (markValue l (pr.first (lower l)) j).third := by
  have b := field_range l hj
  show OwnerFinish.input r ps t ans (2 + (fieldOf l + j - 2)) = _
  rw [show 2 + (fieldOf l + j - 2) = fieldOf l + j by omega]
  exact input_revealed keep w l hj

theorem revealed_last_tip (keep : Stores.OwnerOffer.Batch.Retains s t) (w : HeadTrail pr)
    (h : OwnerFinish.Ranges (OwnerFinish.input r ps t ans)) (l : Layer) {j : Nat}
    (hj : j < count l) (hm : fieldOf l + j = 133) :
    h.head.lastTip.val =
      Alias29.U2752.Verifier.Combine.limbs (markValue l (pr.first (lower l)) j).first
        (markValue l (pr.first (lower l)) j).second
        (markValue l (pr.first (lower l)) j).third := by
  have e : h.head.lastTip.val = OwnerFinish.input r ps t ans (fieldOf l + j) := by
    rw [hm]
    rfl
  rw [e]
  exact input_revealed keep w l hj

#print axioms input_revealed
#print axioms revealed_mark_limbs
#print axioms revealed_last_tip
end Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail
