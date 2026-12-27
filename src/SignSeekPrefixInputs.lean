import SignHeadTransfer
import SignPrefixFixed
import SignOwnerPrefixFields

/-! Statement and proofs; built by the lead before landing.

The two inputs of `Selected.packed` that do not depend on the winning offer, carried from the
original owner seek to the right-child entry through the owner input frame: the selector bits
(the two selector bytes lie below 0x18f8, inside the frame) and `Fixed`, from the trail, the
bounds and `Earlier` transported by `OwnerInputs`. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Place Mark)
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open PathWire (Span Prior SamePads profile owner ownerStart ownerRow)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
attribute [local irreducible] SaltWire.index SaltWire.hide RingRows.price

variable {old d s t entry : MachineState} {p : Place} {n b : Nat} {q : Hash} {a : BitVec 256}

open HeadTrail (Earlier)
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch.Prefix (Fixed)

theorem OwnerInputs.byte (keep : OwnerInputs s t) (r : Reveal.Opening.Row) :
    t.getByte r.slot = s.getByte r.slot := by
  rw [MachineState.getByte, keep]
  · rfl
  · left
    cases r <;> (simp only [Reveal.Opening.Row.slot]; rw [alignToDword_toNat]; decide)

theorem OwnerInputs.bits (keep : OwnerInputs s t) (h : ∀ r : Reveal.Opening.Row, r.bit s) :
    ∀ r : Reveal.Opening.Row, r.bit t := by
  intro r
  unfold Reveal.Opening.Row.bit
  rw [keep.byte r]
  exact h r

theorem OwnerInputs.fixed {f : SaltRecords p a old d s} (keep : OwnerInputs s t)
    (seen : HeadTrail f.prior) (data : HeadTrail.Inputs f.prior)
    (hit : AttachedEntry entry q old d n b a p) (earlier : Earlier (profile p) s) :
    Fixed p t :=
  HeadTrail.fixed_of_earlier (keep.trail (f := f) seen) (keep.bounds (f := f) data) hit
    (keep.earlier earlier)

#print axioms OwnerInputs.byte
#print axioms OwnerInputs.bits
#print axioms OwnerInputs.fixed
end Alias29.U2752.Signer.Scan.Attached.Route
