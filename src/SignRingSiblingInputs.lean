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
  first
    | (rw [Nat.pow_add]; ring)
    | (have e : (2 : Nat)^128 = 2^64 * 2^64 := by norm_num
       rw [e]; ring)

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
