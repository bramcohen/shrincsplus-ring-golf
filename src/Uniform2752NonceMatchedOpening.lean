import Uniform2752NonceMatchedCopies

/-! TagMatchedOpening2752. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 220000
set_option exponentiation.threshold 10000

namespace Uniform2752.Reader.ConcreteKernel
open Finset ShrincsGolf
open _root_.Alias29.U2752 (SignerLog)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures usable)
open Short2755.Primary.RootGame.Alias29.External.Projection (Starts DigTab)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge (PairGrid)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (Tp)
open _root_.Uniform2752.Reader.Prep (Draw Tags)
open Uniform2752.Reader.KernelMatch
  (decode_kernel rowBase oldEligible matchedPerm2752 matchedPerm2752_spec
   matchedPerm2752_raw matchedPerm2752_coin matchedPerm2752_fresh_live)
open Uniform2752.Reader.SourceObservation (stripPrefix gridRow gridTag gridObs)
open scoped Classical BigOperators
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
open Short2755.Primary.RootGame.Alias29.External (Game)
open _root_.Alias29.U2754.Images (Bank)
open _root_.Alias29.U2752 (legacy2752)
noncomputable section
attribute [local irreducible] Bank.book

variable {J Z : Type} [Fintype Z] [DecidableEq J]
  (F : J → Failures) (T : Tags J Z)
  (a : Adversary SignerLog.sub.sizes) (D : Finset Query)
  (Q : ℕ) (R' : Type) [Fintype R']
  (fresh' : Rows T a D R' → Bool)
  (same' : ∀ b l,
    Fintype.card {e : Rows T a D R' // rowBase T a D R' e = b ∧ oldEligible F T a D R' e = l} =
    Fintype.card {e : Rows T a D R' // rowBase T a D R' e = b ∧ fresh' e = l})



open Short2755.Primary.RootGame.Alias29.External.Projection (FibTab)
open Uniform2754.Compiler.Tape
open _root_.Alias29.U2752 (images2752)

variable {B : Type}

variable (H : Rows T a D R' → Starts × DigTab)
    (G : Rows T a D R' → Game _root_.Alias29.Digest.Answer)
    (label : Rows T a D R' → B)

variable (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (d : DirectData (Member F T a D (Tp (min 4 (Q - 2)) × R'))) (f : OwnerInputs (Member F T a D (Tp (min 4 (Q - 2)) × R')))
    (hb : Bank.book ⊆ D) (A : Rows T a D R' → Message → BitVec 256)

open Short2755.Primary.RootGame.Alias29.External (config)
open Short2755.Primary.RootGame.Alias29.External.Projection (opening)

theorem matched_observed :
    letI := liftedMemberTab2752 F T a D Q R' fresh' same'
    ObservedRow (winnerOrdered input (posteriorData d (freshAtMember F T a D Q R' fresh' same') H A G) f hb Q) Q (matchedCopies F T a D Q R' fresh' same' H G label) := by
  intro inst
  letI := liftedMemberTab2752 F T a D Q R' fresh' same'
  intro u
  exact ⟨posteriorGame input d f hb Q (freshAtMember F T a D Q R' fresh' same') H A G u.1,
    posteriorStart input d f hb Q (freshAtMember F T a D Q R' fresh' same') H A G u.1⟩

theorem matched_lookup (u : Member F T a D (Tp (min 4 (Q - 2)) × R') × Tp (Q-6)) :
    letI := liftedMemberTab2752 F T a D Q R' fresh' same'
    let W := winnerOrdered input (posteriorData d (freshAtMember F T a D Q R' fresh' same') H A G) f hb Q
    let r := directRows W hb u.1
    let h := ordinaryHash u.1
    let x := matchedCopies F T a D Q R' fresh' same' H G label u
    r.signing.digest r.menu h = x.head.2 →
      opening (config r.signing.game) (starts r.signing.salt) (r.signing.digest r.menu h) =
        (paidCopy W hb Q x).lookup := by
  intro inst
  letI := liftedMemberTab2752 F T a D Q R' fresh' same'
  exact posteriorOpening input d f hb Q (freshAtMember F T a D Q R' fresh' same') H A G u.1 (ordinaryHash u.1)

variable (dummy : Rows T a D R' → ↥msgCoordinates → BitVec 256)
    (selector : Rows T a D R' → FibTab) (tags : B → TagRecord D)

theorem matched_tag_opening_live (desks : B → ReaderService.Desk images2752.sizes)
    (decode : LiveTagDecode T a D R' fresh' label dummy selector tags) :
    letI := liftedMemberTab2752 F T a D Q R' fresh' same'
    VisibleOpening (winnerOrdered input (posteriorData d (freshAtMember F T a D Q R' fresh' same') H A G) f hb Q) hb Q (matchedCopies F T a D Q R' fresh' same' H G label) (tagLeaf tags desks) := by
  intro inst
  letI := liftedMemberTab2752 F T a D Q R' fresh' same'
  exact tag_opening _ hb Q _ tags desks
    (matched_alignment_live F T a D Q R' fresh' same' H G label dummy selector tags decode)
    (matched_observed F T a D Q R' fresh' same' H G label input d f hb A)

theorem matched_tag_opening (desks : B → ReaderService.Desk images2752.sizes)
    (decode : ∀ y, tags (label y) = freshTag T a D R' dummy selector y) :
    letI := liftedMemberTab2752 F T a D Q R' fresh' same'
    VisibleOpening (winnerOrdered input (posteriorData d (freshAtMember F T a D Q R' fresh' same') H A G) f hb Q) hb Q (matchedCopies F T a D Q R' fresh' same' H G label) (tagLeaf tags desks) :=
  matched_tag_opening_live F T a D Q R' fresh' same' H G label input d f hb A dummy selector tags desks (fun y _ => decode y)

#print axioms matched_observed
#print axioms matched_lookup
#print axioms matched_tag_opening_live
#print axioms matched_tag_opening
end
end Uniform2752.Reader.ConcreteKernel
