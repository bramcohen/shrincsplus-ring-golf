import SignOwnerPairVisit
import SignOwnerLazyNext

/-! Statement and proofs; built by the lead before landing.

From the first pair of the owner prefix, the next menu, the third menu, its dispatch and the draw
after it are all reached inside 50 blocks. The end is an actual `AfterThird` witness, and the walk
from the pair endpoint to it keeps the offer counter and the caller link, so the callback credits
are unchanged. -/
namespace Alias29.U2752.Signer.Scan.VisitData.OwnerLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open Attached
open Attached.Route (AfterPair AfterThird Third)
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1500000
attribute [local irreducible] SaltWire.index SaltWire.hide RingRows.price menuPrice seekPrice

variable {old d w v t : MachineState} {q : Hash} {p : Place} {n b : Nat}

theorem pair_to_third (r : AfterPair region old d p n b q w v t)
    (support : ∀ x, region x → Retained x) :
    Piece image q (fun y => (∃ m u k, AfterThird region old d p n b q w v m u y k) ∧
      Transfer t y) t 50 := by
  obtain ⟨u,k,_,step,nm⟩ := r.nextMenu
  have first : Piece image q (Eq u) t 0 := ⟨k,.steps step (.next rfl)⟩
  refine PaidSign.Piece.bind (c := 50) first ?_
  rintro _ rfl
  refine PaidSign.Piece.bind (c := 1) (nm.third support) ?_
  intro t3 visit
  obtain ⟨u3,out⟩ := visit.finish support
  obtain ⟨j,k3,run,_,cost⟩ := out.path
  have step3 : Piece image q (Eq u3) t3 1 := ⟨k3,run.segment.weaken (by omega) le_rfl⟩
  refine PaidSign.Piece.bind (c := 0) step3 ?_
  rintro _ rfl
  obtain ⟨y,k4,res⟩ := out.next support
  have frame := r.walkFrame.symm.trans res.walkFrame
  exact ⟨_,.steps res.next.steps (.next ⟨⟨t3,u3,k4,res⟩,
    ⟨frame.base,frame.ctrl,frame.link,frame.credits,frame.frame⟩⟩)⟩

#print axioms pair_to_third
end Alias29.U2752.Signer.Scan.VisitData.OwnerLoop
