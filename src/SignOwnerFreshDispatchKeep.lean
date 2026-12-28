import SignOwnerThirdDraw

/-! Statement and proofs; built by the lead before landing.

The dispatch decision of the third menu changes memory only at the state word of the third parent, so
the word at the parent record plus 16 is the same after the decision: the parent record lies outside
the frames at the parent pointer. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Place Mark)
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open Stores
open Owner (Height Target)
set_option autoImplicit false

theorem ThirdDecision.parent_link {h : Height} {o : Nat} {s t : MachineState}
    (d : ThirdDecision h o s t) :
    t.getMem (h.parentRecord + 16) = s.getMem (h.parentRecord + 16) := by
  apply d.mem
  unfold thirdParent
  split <;> cases h <;> decide +kernel

#print axioms ThirdDecision.parent_link
end Alias29.U2752.Signer.Scan.Attached.Route
