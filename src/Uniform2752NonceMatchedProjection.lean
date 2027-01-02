import Uniform2752NonceMatchedOpening
import Uniform2752NonceTagProjection

/-! InstalledTagProjection2752. -/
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

variable (dummy : Rows T a D R' → ↥msgCoordinates → BitVec 256)
    (selector : Rows T a D R' → FibTab) (tags : B → TagRecord D)


open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge

theorem matched_tag_projection_live (desks : B → ReaderService.Desk images2752.sizes)
    (decode : LiveTagDecode T a D R' fresh' label dummy selector tags) :
    letI := liftedMemberTab2752 F T a D Q R' fresh' same'
    let W := winnerOrdered input (posteriorData d (freshAtMember F T a D Q R' fresh' same') H A G) f hb Q
    let xs := matchedCopies F T a D Q R' fresh' same' H G label
    ∀ pre need (r : B × ReaderLeaf.DeskKey → Fin 14) cost,
      TagProjectionTask W hb Q xs tags desks pre need r cost := by
  intro inst
  letI := liftedMemberTab2752 F T a D Q R' fresh' same'
  intro W xs pre need r cost
  exact installed_tag_projection W hb Q xs tags desks pre need r cost
    (matched_alignment_live F T a D Q R' fresh' same' H G label dummy selector tags decode)
    (matched_observed F T a D Q R' fresh' same' H G label input d f hb A)

theorem matched_tag_projection (desks : B → ReaderService.Desk images2752.sizes)
    (decode : ∀ y, tags (label y) = freshTag T a D R' dummy selector y) :
    letI := liftedMemberTab2752 F T a D Q R' fresh' same'
    let W := winnerOrdered input (posteriorData d (freshAtMember F T a D Q R' fresh' same') H A G) f hb Q
    let xs := matchedCopies F T a D Q R' fresh' same' H G label
    ∀ pre need (r : B × ReaderLeaf.DeskKey → Fin 14) cost,
      TagProjectionTask W hb Q xs tags desks pre need r cost :=
  matched_tag_projection_live F T a D Q R' fresh' same' H G label input d f hb A dummy selector tags desks (fun y _ => decode y)

#print axioms matched_tag_projection_live
#print axioms matched_tag_projection
end
end Uniform2752.Reader.ConcreteKernel
