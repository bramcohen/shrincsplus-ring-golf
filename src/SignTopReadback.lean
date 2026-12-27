import SignHeadTopInputs
import SignHeadExact
import SignOwnerPrefixFields
import SignOwnerRanges
import VerifierWireFixed2752

/-! Statement and proofs; built by the lead before landing.

For the signature built from the retained owner inputs with `Ranges.head.attach`, the verifier's
wide read of the top quotient at the fixed slot is the quotient of the opposite top child of the
executed HT3 opening. The packing field 139 is carried unchanged from the head, where it is the
stored opposite quotient. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752
open Uniform2752.Digest (Place)
open PathWire (Prior)
open Uniform2752.Visit.HT3 (OpenScan Opened)
open Alias29.U2752.Top (Top2752)
open Lower (Pairs)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1300000

variable {d s t u v : MachineState} {p : Place} {pr : Prior p d s} {r : Nat} {ps : Pairs}
  {ans : BitVec 256} {k : Fin 4}

theorem top_readback (keep : Stores.OwnerOffer.Batch.Retains s t) (w : HeadTrail pr)
    (z : Blank d) {S : OpenScan} {tt : Top2752 S.toScan} {o : Opened}
    (hr : HT3.Opening.AtHT2 d u S tt p o)
    (h : OwnerFinish.Ranges (OwnerFinish.input r ps t ans)) (ys : OwnerCodec.Path k)
    (f : Verifier.FixedWire.Fields v (h.head.attach ys)) :
    Verifier.Last.wide (v.getMem 12608) (v.getMem 12616) = Top.quotient o.other := by
  have e := Verifier.FixedWire.Fields.quotient f
  have g : (h.head.attach ys).top.val = OwnerFinish.input r ps t ans 139 := rfl
  have un : ¬Stores.OwnerOffer.Batch.Prefix.Replaced 139 := by
    unfold Stores.OwnerOffer.Batch.Prefix.Replaced
    omega
  rw [e, g, Stores.OwnerOffer.Batch.Prefix.fixed_input keep r ps ans 139 (by omega) un,
    other_value w z, other_eq_opposite hr.out]
  exact hr.opposite

#print axioms top_readback
end Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail
