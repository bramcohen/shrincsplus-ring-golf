import SignWinningMarks
import VerifierPairsEndFields
import VerifierPlainWire

/-! Statement and proofs; built by the lead before landing.

The verifier reads the first layer from the typed marks `46+j` of the signature: the twelve plain
marks `j < 12` through `LayerFields.marks` and the nine absorbing tips `12+i` through
`PairsEnd.tip`. For the signature attached to the ranges of the packing inputs these are the limb
values of the winning bank records `j` and `12+i` of the same chain. -/
namespace Alias29.U2752.Signer.Scan.OwnerFinish
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open OwnerCodec (tip)
open Lower (Pairs)
open Reveal (lowerValue)
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1100000

variable {t : MachineState} {r : Nat} {ps : Pairs} {ans : BitVec 256} {k : Fin 4}

private theorem mark_val (h : Ranges (input r ps t ans)) {n : Nat} (hn : n < 131) (j : Fin 21)
    (e : n = 46 + j.val) :
    (h.head.marks ⟨n,hn⟩).val =
      Alias29.U2752.Verifier.Combine.limbs (lowerValue (tip r ps t) (winningMark ans j)).first
        (lowerValue (tip r ps t) (winningMark ans j)).second
        (lowerValue (tip r ps t) (winningMark ans j)).third := by
  subst e
  exact (winning_mark_limbs h j).1

theorem winning_plain (h : Ranges (input r ps t ans)) (ys : OwnerCodec.Path k) (i : Nat)
    (hi : i < 12) :
    Verifier.LayerFields.marks (h.head.attach ys) 0 i =
      BitVec.ofNat 129 (Alias29.U2752.Verifier.Combine.limbs
        (lowerValue (tip r ps t) (winningMark ans ⟨i, by omega⟩)).first
        (lowerValue (tip r ps t) (winningMark ans ⟨i, by omega⟩)).second
        (lowerValue (tip r ps t) (winningMark ans ⟨i, by omega⟩)).third) := by
  have first : Verifier.Plain.first 0 = 48 := rfl
  have idx : Verifier.LayerFields.index 0 i = 46 + i := by
    unfold Verifier.LayerFields.index
    omega
  have hb : Verifier.LayerFields.index 0 i < 131 := by omega
  unfold Verifier.LayerFields.marks
  rw [dif_pos hb]
  show BitVec.ofNat 129 (h.head.marks ⟨Verifier.LayerFields.index 0 i, hb⟩).val = _
  rw [mark_val h hb ⟨i, by omega⟩ idx]

theorem winning_tip (h : Ranges (input r ps t ans)) (ys : OwnerCodec.Path k) (i : Fin 9) :
    Verifier.PairsEnd.tip (h.head.attach ys) 0 i =
      Alias29.U2752.Verifier.Combine.limbs
        (lowerValue (tip r ps t) (winningMark ans ⟨12 + i.val, by omega⟩)).first
        (lowerValue (tip r ps t) (winningMark ans ⟨12 + i.val, by omega⟩)).second
        (lowerValue (tip r ps t) (winningMark ans ⟨12 + i.val, by omega⟩)).third := by
  have first : Verifier.Plain.first 0 = 48 := rfl
  have plain : (Uniform2752.CountScreen.layer (0 : Fin 4).val).plain = 12 := by
    first | decide | decide +kernel
  have idx : Verifier.LayerFields.index 0 (Verifier.Absorb.index 0 i.val) = 46 + (12 + i.val) := by
    unfold Verifier.LayerFields.index Verifier.Absorb.index
    omega
  have hb : Verifier.LayerFields.index 0 (Verifier.Absorb.index 0 i.val) < 131 := by omega
  unfold Verifier.PairsEnd.tip
  simp only [dif_pos hb]
  exact mark_val h hb ⟨12 + i.val, by omega⟩ idx

#print axioms winning_plain
#print axioms winning_tip
end Alias29.U2752.Signer.Scan.OwnerFinish
