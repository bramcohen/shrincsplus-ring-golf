import SignHeadExact
import SignOwnerPrefixFields
import SignOwnerRanges
import VerifierWireFixed2752

/-! Statement and proofs; built by the lead before landing.

For the signature built from the retained owner inputs with `Ranges.head.attach`, the verifier's
fixed-slot readback of each leaf nonce and each leaf sibling quotient is the signer's own record:
the nonce is `HeadTrail.nonces` and the sibling quotient is `labels` divided by `divisor`, in wire
order. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752
open Uniform2752.Digest (Place)
open PathWire (Prior)
open Lower (Pairs)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1300000

variable {d s t v : MachineState} {p : Place} {pr : Prior p d s} {r : Nat} {ps : Pairs}
  {ans : BitVec 256} {k : Fin 4}

private theorem unreplaced_nonce (j : Fin 4) :
    ¬Stores.OwnerOffer.Batch.Prefix.Replaced (134 + j.val) := by
  unfold Stores.OwnerOffer.Batch.Prefix.Replaced
  omega

private theorem unreplaced_leaf (j : Fin 4) :
    ¬Stores.OwnerOffer.Batch.Prefix.Replaced (140 + j.val) := by
  unfold Stores.OwnerOffer.Batch.Prefix.Replaced
  omega

theorem leaf_nonce_readback (keep : Stores.OwnerOffer.Batch.Retains s t) (w : HeadTrail pr)
    (z : Blank d) (h : OwnerFinish.Ranges (OwnerFinish.input r ps t ans))
    (ys : OwnerCodec.Path k)
    (f : Verifier.FixedWire.Fields v (h.head.attach ys)) (j : Fin 4) :
    (v.getMem (Verifier.Combine.slot 0x30a0 j.val)).toNat = (nonces pr j).toNat := by
  have e := Verifier.FixedWire.Fields.nonce f j
  have g : ((h.head.attach ys).leafNonce j).val = OwnerFinish.input r ps t ans (134 + j.val) :=
    rfl
  rw [e, g, Stores.OwnerOffer.Batch.Prefix.fixed_input keep r ps ans (134 + j.val)
    (by omega) (unreplaced_nonce j)]
  exact nonce_value w z j

theorem leaf_sibling_readback (keep : Stores.OwnerOffer.Batch.Retains s t) (w : HeadTrail pr)
    (z : Blank d) (h : OwnerFinish.Ranges (OwnerFinish.input r ps t ans))
    (ys : OwnerCodec.Path k)
    (f : Verifier.FixedWire.Fields v (h.head.attach ys)) (j : Fin 4) :
    Verifier.Last.wide (v.getMem (Verifier.Combine.slot 0x3160 j.val))
      (v.getMem (Verifier.Combine.slot 0x3160 j.val + 8)) = labels pr j / divisor j := by
  have e := Verifier.FixedWire.Fields.sibling f j
  have g : ((h.head.attach ys).leaf j).val = OwnerFinish.input r ps t ans (140 + j.val) := rfl
  dsimp only at e
  rw [e, g, Stores.OwnerOffer.Batch.Prefix.fixed_input keep r ps ans (140 + j.val)
    (by omega) (unreplaced_leaf j)]
  exact carry_value w z j

#print axioms leaf_nonce_readback
#print axioms leaf_sibling_readback
end Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail
