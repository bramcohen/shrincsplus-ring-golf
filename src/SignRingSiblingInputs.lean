import SignOwnerPrefixFields
import SignRingSeekFields
import VerifierCombineWords

/-! Statement and proofs; built by the lead before landing.

The ring siblings are copied unchanged into the fields 4 to 47, so the numeric value of the
packing input at the field `4+i` is the value whose three limbs are the words at stride 32 from
8288 in the pre-copy state, in the limb form the verifier reads back (`Combine.limbs`). -/
namespace Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch.Prefix
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Place)
open Lower (Pairs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

theorem words_limbs (x y z : Word) :
    (z ++ (y ++ x)).toNat = Alias29.U2752.Verifier.Combine.limbs x y z := by
  rw [BitVec.toNat_append, BitVec.toNat_append]
  unfold Alias29.U2752.Verifier.Combine.limbs
  have hx := x.isLt
  have hy := y.isLt
  have h1 : y.toNat <<< 64 ||| x.toNat = y.toNat <<< 64 + x.toNat :=
    (Nat.shiftLeft_add_eq_or_of_lt hx _).symm
  rw [h1]
  have h2 : y.toNat <<< 64 + x.toNat < 2 ^ (64 + 64) := by
    rw [Nat.shiftLeft_eq, Nat.pow_add]
    omega
  rw [← Nat.shiftLeft_add_eq_or_of_lt h2, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.pow_add]
  ring

theorem sibling_limbs {start t z : MachineState} {r : Nat} {ps : Pairs} {ans : BitVec 256}
    (keep : Retains start t)
    (copy : ∀ i, i < 44 → ∀ x, Row2.Lane x →
      start.getMem (Row2.dst .siblings i + x) = z.getMem (Row2.src 8288 i + x))
    {i : Nat} (hi : i < 44) :
    OwnerFinish.input r ps t ans (4 + i) =
      Alias29.U2752.Verifier.Combine.limbs (z.getMem (Row2.src 8288 i))
        (z.getMem (Row2.src 8288 i + 8)) (z.getMem (Row2.src 8288 i + 16)) := by
  have un : ¬Replaced (4 + i) := by
    unfold Replaced
    omega
  rw [fixed_input keep r ps ans (4 + i) (by omega) un,
    Stores.Menu.sibling_triple copy hi, words_limbs]

#print axioms words_limbs
#print axioms sibling_limbs
end Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch.Prefix
