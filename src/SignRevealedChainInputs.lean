import SignRevealedMarks
import VerifierPairsEndFields
import VerifierPlainWire

/-! Statement and proofs; built by the lead before landing.

The verifier reads the plain marks of the layer `L` with `LayerFields.marks` and its nine
absorbing tips with `PairsEnd.tip`, the last one of the third layer being the last tip of the
signature. For the signature attached to the ranges of the packing inputs, these are the limb
values of the records revealed by the matching lower tree: the layers 1 to 3 of the verifier are
the trees `ht0` to `ht2`, given by the hypotheses on the first field and the record count. -/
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
  {ans : BitVec 256} {k : Fin 4}

private theorem bounds (l : Layer) : 69 ≤ fieldOf l ∧ fieldOf l + count l ≤ 134 := by
  cases l <;> simp only [fieldOf, count] <;> omega

private theorem mark_at (keep : Stores.OwnerOffer.Batch.Retains s t) (w : HeadTrail pr)
    (h : OwnerFinish.Ranges (OwnerFinish.input r ps t ans)) (l : Layer) {j n : Nat}
    (hj : j < count l) (hn : n < 131) (e : n + 2 = fieldOf l + j) :
    (h.head.marks ⟨n, hn⟩).val =
      Alias29.U2752.Verifier.Combine.limbs (markValue l (pr.first (lower l)) j).first
        (markValue l (pr.first (lower l)) j).second
        (markValue l (pr.first (lower l)) j).third := by
  have e' : n = fieldOf l + j - 2 := by omega
  subst e'
  exact revealed_mark_limbs keep w h l hj (by omega)

theorem revealed_plain (keep : Stores.OwnerOffer.Batch.Retains s t) (w : HeadTrail pr)
    (h : OwnerFinish.Ranges (OwnerFinish.input r ps t ans)) (ys : OwnerCodec.Path k)
    (L : Fin 4) (l : Layer) (hf : Verifier.Plain.first L = fieldOf l)
    (hp : (CountScreen.layer L.val).plain + 9 = count l) (i : Nat)
    (hi : i < (CountScreen.layer L.val).plain) :
    Verifier.LayerFields.marks (h.head.attach ys) L i =
      BitVec.ofNat 129 (Alias29.U2752.Verifier.Combine.limbs
        (markValue l (pr.first (lower l)) i).first (markValue l (pr.first (lower l)) i).second
        (markValue l (pr.first (lower l)) i).third) := by
  have bd := bounds l
  have hj : i < count l := by omega
  have idx : Verifier.LayerFields.index L i = fieldOf l - 2 + i := by
    unfold Verifier.LayerFields.index
    rw [hf]
  have hb : Verifier.LayerFields.index L i < 131 := by omega
  unfold Verifier.LayerFields.marks
  rw [dif_pos hb]
  show BitVec.ofNat 129 (h.head.marks ⟨Verifier.LayerFields.index L i, hb⟩).val = _
  rw [mark_at keep w h l hj hb (by omega)]

theorem revealed_tip (keep : Stores.OwnerOffer.Batch.Retains s t) (w : HeadTrail pr)
    (h : OwnerFinish.Ranges (OwnerFinish.input r ps t ans)) (ys : OwnerCodec.Path k)
    (L : Fin 4) (l : Layer) (hf : Verifier.Plain.first L = fieldOf l)
    (hp : (CountScreen.layer L.val).plain + 9 = count l) (i : Fin 9) :
    Verifier.PairsEnd.tip (h.head.attach ys) L i =
      Alias29.U2752.Verifier.Combine.limbs
        (markValue l (pr.first (lower l)) ((CountScreen.layer L.val).plain + i.val)).first
        (markValue l (pr.first (lower l)) ((CountScreen.layer L.val).plain + i.val)).second
        (markValue l (pr.first (lower l)) ((CountScreen.layer L.val).plain + i.val)).third := by
  have bd := bounds l
  have hj : (CountScreen.layer L.val).plain + i.val < count l := by omega
  have idx : Verifier.LayerFields.index L (Verifier.Absorb.index L i.val) =
      fieldOf l - 2 + ((CountScreen.layer L.val).plain + i.val) := by
    unfold Verifier.LayerFields.index Verifier.Absorb.index
    rw [hf]
  unfold Verifier.PairsEnd.tip
  by_cases lt : fieldOf l + ((CountScreen.layer L.val).plain + i.val) < 133
  · have hb : Verifier.LayerFields.index L (Verifier.Absorb.index L i.val) < 131 := by omega
    simp only [dif_pos hb]
    exact mark_at keep w h l hj hb (by omega)
  · have hb : ¬Verifier.LayerFields.index L (Verifier.Absorb.index L i.val) < 131 := by omega
    simp only [dif_neg hb]
    exact revealed_last_tip keep w h l hj (by omega)

#print axioms revealed_plain
#print axioms revealed_tip
end Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail
