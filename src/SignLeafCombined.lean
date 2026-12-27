import SignLeafReadback
import VerifierPlainResult

/-! Statement and proofs; built by the lead before landing.

The leaf quotient of the signature built from the retained owner inputs is the signer's label
divided by the divisor, and the divisors are the verifier's carry counts. With the draw carry equal
to the remainder, the verifier's combined leaf value is the signer's label itself, so a label
below the layer radix is exactly the verifier's small check. -/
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

theorem divisor_newCT (l : Fin 4) : divisor l = Uniform2752.CountScreen.newCT l.val := by
  exact four (P := fun i : Fin 4 => divisor i = Uniform2752.CountScreen.newCT i.val)
    (by decide) (by decide) (by decide) (by decide) l

private theorem unreplaced_leaf' (j : Fin 4) :
    ¬Stores.OwnerOffer.Batch.Prefix.Replaced (140 + j.val) := by
  unfold Stores.OwnerOffer.Batch.Prefix.Replaced
  omega

theorem leaf_value (keep : Stores.OwnerOffer.Batch.Retains s t) (w : HeadTrail pr)
    (z : Blank d) (h : OwnerFinish.Ranges (OwnerFinish.input r ps t ans))
    (ys : OwnerCodec.Path k) (l : Fin 4) :
    ((h.head.attach ys).leaf l).val = labels pr l / divisor l := by
  have g : ((h.head.attach ys).leaf l).val = OwnerFinish.input r ps t ans (140 + l.val) := rfl
  rw [g, Stores.OwnerOffer.Batch.Prefix.fixed_input keep r ps ans (140 + l.val)
    (by omega) (unreplaced_leaf' l)]
  exact carry_value w z l

theorem combined_label (keep : Stores.OwnerOffer.Batch.Retains s t) (w : HeadTrail pr)
    (z : Blank d) (h : OwnerFinish.Ranges (OwnerFinish.input r ps t ans))
    (ys : OwnerCodec.Path k) (l : Fin 4) (v : Uniform2752.CountScreen.Draw.Entry l.val)
    (hv : v.carry = labels pr l % divisor l) :
    Verifier.LayerFields.combined (h.head.attach ys) l v = labels pr l := by
  unfold Verifier.LayerFields.combined
  rw [leaf_value keep w z h ys l, hv, ← divisor_newCT l]
  exact Nat.div_add_mod' _ _

theorem combined_small (keep : Stores.OwnerOffer.Batch.Retains s t) (w : HeadTrail pr)
    (z : Blank d) (h : OwnerFinish.Ranges (OwnerFinish.input r ps t ans))
    (ys : OwnerCodec.Path k) (l : Fin 4) (v : Uniform2752.CountScreen.Draw.Entry l.val)
    (hv : v.carry = labels pr l % divisor l) (hb : labels pr l < Verifier.LayerCheck.radix l) :
    Verifier.LayerFields.combined (h.head.attach ys) l v < Verifier.LayerCheck.radix l := by
  rw [combined_label keep w z h ys l v hv]
  exact hb

#print axioms divisor_newCT
#print axioms leaf_value
#print axioms combined_label
#print axioms combined_small
end Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail
