import Uniform2752NoncePosteriorStart
import ReaderConcreteKernel2752

/-! NoncePosteriorStart2752. -/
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


def freshAtMember (t : Member F T a D (Tp (min 4 (Q - 2)) × R')) : Rows T a D R' :=
  (stripPrefix T a D Q R' (liftedPerm2752 F T a D Q R' fresh' same' t.val)).1

theorem freshAtMember_live (u : Member F T a D (Tp (min 4 (Q - 2)) × R')) :
    fresh' (freshAtMember F T a D Q R' fresh' same' u) = true := by
  rw [freshAtMember, liftedPerm2752_row]
  let v : Member F T a D R' :=
    ⟨(stripPrefix T a D Q R' u.val).1, u.property⟩
  exact matchedPerm2752_fresh_live F T a D R' fresh' same' v

variable (H : Rows T a D R' → Starts × DigTab)
    (t : Member F T a D (Tp (min 4 (Q - 2)) × R'))

theorem freshAtMember_head :
    H (freshAtMember F T a D Q R' fresh' same' t) =
      obsHead_of_perm F T a D R' fresh' same' H (stripPrefix T a D Q R' t.val).1 :=
  congrArg H (liftedPerm2752_row F T a D Q R' fresh' same' t.val)

theorem matchedWinnerStart (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (d : DirectData (Member F T a D (Tp (min 4 (Q - 2)) × R')))
    (f : OwnerInputs (Member F T a D (Tp (min 4 (Q - 2)) × R')))
    (hb : Bank.book ⊆ D) (A : Rows T a D R' → Message → BitVec 256)
    (G : Rows T a D R' → Game _root_.Alias29.Digest.Answer) :
    letI := liftedMemberTab2752 F T a D Q R' fresh' same'
    let e := freshAtMember F T a D Q R' fresh' same'
    let W := winnerOrdered input (posteriorData d e H A G) f hb Q
    starts (directRows W hb t).signing.salt =
      (obsHead_of_perm F T a D R' fresh' same' H (stripPrefix T a D Q R' t.val).1).1 := by
  intro inst e W
  letI := liftedMemberTab2752 F T a D Q R' fresh' same'
  exact (posteriorStart input d f hb Q e H A G t).trans
    (congrArg Prod.fst (freshAtMember_head F T a D Q R' fresh' same' H t))

#print axioms freshAtMember_live
#print axioms freshAtMember_head
#print axioms matchedWinnerStart
end
end Uniform2752.Reader.ConcreteKernel
