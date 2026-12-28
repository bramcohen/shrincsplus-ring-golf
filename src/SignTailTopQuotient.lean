import SignTailNonce
import SignTopReadback
import SignWireTopField

/-! Statement and proofs; built by the lead before landing.

The top field of the issued signature is the quotient of the opposite top child of the executed HT3
opening. The field 139 is read from the original triple of the pre-offer memory, no replacement
touches it, and the head carries there the stored opposite quotient. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752
open Uniform2752.Digest (Place)
open Uniform2752.Visit.HT3 (OpenScan Opened)
open Alias29.U2752.Top (Top2752)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1300000

theorem top_issued {p : Place} {a : BitVec 256} {old d s t v u : MachineState}
    {f : Records p a old d s} {h : Hash} {sig : Wire.Sig2752 (PathWire.profile p)} {cost : Nat}
    (tl : Records.Tail f h t sig v cost) (w : HeadTrail f.prior) (z : Blank d)
    {S : OpenScan} {tt : Top2752 S.toScan} {o : Opened}
    (hr : HT3.Opening.AtHT2 d u S tt p o) :
    sig.top.val = Top.quotient o.other := by
  have e : (Wire.fields sig)[139]? = (f.emittedFields h)[139]? := by rw [tl.fields]
  rw [Alias29.U2752.Wire.fields_top, Records.emittedFields,
    List.getElem?_append_left (by simp), List.getElem?_ofFn] at e
  have e' : sig.top.val = OwnerFinish.input (PathWire.ownerRow a (PathWire.profile p))
      (PathWire.observed (PathWire.profile p) (PathWire.ownerRow a (PathWire.profile p)) s) s
      (h (Stores.OwnerOffer.query s)) 139 := by
    simpa using e
  have un : ¬Stores.OwnerOffer.Batch.Prefix.Replaced 139 := by
    unfold Stores.OwnerOffer.Batch.Prefix.Replaced
    omega
  rw [e', Stores.OwnerOffer.Batch.Prefix.fixed_input (Stores.OwnerOffer.Batch.Retains.refl s) _ _ _
    139 (by omega) un, other_value w z, other_eq_opposite hr.out]
  exact hr.opposite

#print axioms top_issued
end Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail
