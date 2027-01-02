import Uniform2752NonceTagSource
import Uniform2752NoncePosteriorMatched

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

def matchedCopies (u : Member F T a D (Tp (min 4 (Q - 2)) × R') × Tp (Q-6)) :
    PaidCopy (Member F T a D (Tp (min 4 (Q - 2)) × R')) B (Q-6) :=
  let y := freshAtMember F T a D Q R' fresh' same' u.1
  ⟨u.1,u.2,label y,H y,G y⟩

variable (dummy : Rows T a D R' → ↥msgCoordinates → BitVec 256)
    (selector : Rows T a D R' → FibTab) (tags : B → TagRecord D)

def freshTag (y : Rows T a D R') : TagRecord D :=
  ⟨y.2.1.1,spliceMsg y.2.2.1 (dummy y),coinAt T a D R' y,selector y⟩

def LiveTagDecode : Prop :=
  ∀ y, fresh' y = true → tags (label y) = freshTag T a D R' dummy selector y

theorem matched_alignment_live (decode : LiveTagDecode T a D R' fresh' label dummy selector tags) :
    letI := liftedMemberTab2752 F T a D Q R' fresh' same'
    MemberAlignment Q (matchedCopies F T a D Q R' fresh' same' H G label) tags := by
  intro inst
  letI := liftedMemberTab2752 F T a D Q R' fresh' same'
  intro u
  let y := freshAtMember F T a D Q R' fresh' same' u.1
  change (tags (label y)).raw = u.1.val.2.1.1 ∧
    cleanTab (tags (label y)).spliced = cleanTab y.2.2.1 ∧
    (tags (label y)).coins = coinAt T a D (Tp (min 4 (Q-2)) × R') u.1.val
  rw [decode y (freshAtMember_live F T a D Q R' fresh' same' u.1)]
  exact ⟨liftedPerm2752_raw F T a D Q R' fresh' same' u.1.val,
    cleanTab_spliceMsg y.2.2.1 (dummy y),
    liftedPerm2752_coin F T a D Q R' fresh' same' u.1.val⟩

theorem matched_alignment (decode : ∀ y, tags (label y) = freshTag T a D R' dummy selector y) :
    letI := liftedMemberTab2752 F T a D Q R' fresh' same'
    MemberAlignment Q (matchedCopies F T a D Q R' fresh' same' H G label) tags :=
  matched_alignment_live F T a D Q R' fresh' same' H G label dummy selector tags (fun y _ => decode y)

#print axioms matchedCopies
#print axioms matched_alignment_live
#print axioms matched_alignment
end
end Uniform2752.Reader.ConcreteKernel
