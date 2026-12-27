import SignOwnerReturned
import SignHeadExact
import SignHistoryAttached

/-! Statement and proofs; built by the lead before landing.

The salt of the issued signature is the field zero of the emitted list. No replacement touches
the field zero, so it is read from the original triple, and the head carries there the live nonce
of the attached entry: `sig.salt.val` is the value of `Loop.nonce` at the remaining counter. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752
open Uniform2752.Digest (Place)
open PathWire (Prior)
open Lower (Pairs)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1300000

theorem input_zero (r : Nat) (ps : Pairs) (s : MachineState) (ans : BitVec 256) :
    OwnerFinish.input r ps s ans 0 = (PackValue.triple s.mem 0).toNat := by
  unfold OwnerFinish.input
  rw [OwnerFinish.expected, dif_neg (by omega), OwnerCodec.replacement, if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), Option.getD_none]

theorem salt_issued {p : Place} {a : BitVec 256} {old d s t v : MachineState}
    {f : Records p a old d s} {h : Hash} {sig : Wire.Sig2752 (PathWire.profile p)} {cost : Nat}
    (tl : Records.Tail f h t sig v cost) (w : HeadTrail f.prior) (z : Blank d)
    {entry : MachineState} {q : Hash} {n b : Nat} (hit : AttachedEntry entry q old d n b a p) :
    sig.salt.val = (Loop.nonce (Loop.baseOf entry q) (2^25) n).val := by
  have e : (Wire.fields sig)[0]? = (f.emittedFields h)[0]? := by rw [tl.fields]
  rw [Records.emittedFields, List.getElem?_append_left (by simp), List.getElem?_ofFn] at e
  simp only [Wire.fields, List.getElem?_cons_zero] at e
  have e' : sig.salt.val = OwnerFinish.input (PathWire.ownerRow a (PathWire.profile p))
      (PathWire.observed (PathWire.profile p) (PathWire.ownerRow a (PathWire.profile p)) s) s
      (h (Stores.OwnerOffer.query s)) 0 := by
    simpa using e
  rw [e', input_zero]
  exact salt_value w z hit

#print axioms input_zero
#print axioms salt_issued
end Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail
