import SignOwnerPrefixFields
import SignRingSeekFields
import SignRingSiblingInputs

/-! Statement and proofs; built by the lead before landing.

The ring guard is copied unchanged into the packing field 1, so the numeric value of the packing
input at the field 1 is the value whose three limbs are the words at 8192, 8200 and 8216 of the
pre-copy state, in the limb form the verifier reads back (`Combine.limbs`). -/
namespace Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch.Prefix
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Place)
open Lower (Pairs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

theorem guard_limbs {start t z : MachineState} {r : Nat} {ps : Pairs} {ans : BitVec 256}
    (keep : Retains start t)
    (copy : ∀ k, Row2.Lane k → start.getMem (0x70018 + k) = z.getMem (8192 + k)) :
    OwnerFinish.input r ps t ans 1 =
      Alias29.U2752.Verifier.Combine.limbs (z.getMem 8192) (z.getMem (8192 + 8))
        (z.getMem (8192 + 16)) := by
  have un : ¬Replaced 1 := by
    unfold Replaced
    omega
  rw [fixed_input keep r ps ans 1 (by omega) un, Stores.Menu.guard_triple copy,
    words_limbs]

#print axioms guard_limbs
end Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch.Prefix
