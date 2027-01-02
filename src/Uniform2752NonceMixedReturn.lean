import Uniform2752NonceMixedStart
import Uniform2752NonceMixedReads
import Uniform2752NonceOwnerPublic
import SignLogA5TipReturn2752

/-! Actual mixed launch at an owner tip. See NonceMixedReturn2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Attached.Route (height)
open Stores.Owner (Height)
open Cache (Slot)
open Reserve (rank)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
  (vectorAt physicalZeros mixedProbeReads)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3000000

theorem mixedTipReturn {x : Paid} {oracle : Hash} {h : Height} {s t a b : MachineState}
    {A c : ℕ → ℕ} {L : Finset (Slot h)} {j y : ℕ}
    (size : h = height x.p) (pos : OfferAt x.p a) (start : LocalSeek x.p y b)
    (same : vectorAt x.p (physicalZeros x.sk x.h x.p) x.h =
      vectorAt x.p (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.canonical x.p) oracle)
    (agree : ∀ Q, _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.publicAt x.p Q → oracle Q = x.h Q)
    (held : Held a b s t)
    (old : BothFor (mixedMenu a b) x A c L s t) (leaf : h.count ≤ j) (hi : j < 2*h.count)
    (left : AtTip h c s j) (right : AtTip h c t j)
    (spine : Spine h c s t j) (rest : Resting h A c s t 0) :
    ∃ u v len M, OwnerWalkFor x.h oracle x.p s t u v len ∧
      BoundaryFor (mixedMenu a b) x h u v M ∧ M+(6+len) ≤ rank A c L s j := by
  subst h
  refine tipReturnFor (D := mixedMenu a b) (pos.move held.left) (start.pos.move held.right)
    ?_ (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.rootAnswers agree) old leaf hi left right spine rest
  intro o _
  obtain ⟨a',history,rows,_⟩ := old.origins.history
  exact mixedProbeReads rows history start (a₀ := a) old.ctx.data same
    (left.entry old.ok.book.left leaf hi).1 (left.tipBound leaf hi) o

#print axioms mixedTipReturn
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
