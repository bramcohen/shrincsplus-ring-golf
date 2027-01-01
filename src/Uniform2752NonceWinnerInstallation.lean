import Uniform2752NoncePrefixIssued
import Uniform2752NonceReachedReplay

/-! NonceWinnerInstallation2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open CappedWriter (size programs)
open Channel Channel.Live Uniform2752.Reader.PM
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open _root_.Uniform2752.Reader.Prep (Tags)
open _root_.Alias29.U2754.Images
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
attribute [local irreducible] Bank.book

open _root_.Alias29.U2752 (legacy2752)
namespace SignedRow
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    [MemberTab (Member F T a D R) D]
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (d : DirectData (Member F T a D R)) (f : OwnerInputs (Member F T a D R))
    (hb : Bank.book ⊆ D) (Q : ℕ)
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)
    (inside : trialSites a Q ⊆ D)

def winnerData : DirectData (Member F T a D R) :=
  { d with row := fun t =>
      let r := d.row t
      let s := issuedSource (paidOrderedData d (offerInputs input f) hb Q) hb Q t
      { r with signing := { r.signing with accepted := s.Wins D } } }

theorem winnerSource (t : Member F T a D R) :
    issuedSource (paidOrderedData (winnerData input d f hb Q) (offerInputs input f) hb Q) hb Q t =
      issuedSource (paidOrderedData d (offerInputs input f) hb Q) hb Q t := rfl

theorem winnerAccepted (t : Member F T a D R) :
    (paidOrderedRows (winnerData input d f hb Q) (offerInputs input f) hb Q t).signing.accepted =
      (issuedSource (paidOrderedData d (offerInputs input f) hb Q) hb Q t).Wins D := rfl

theorem issuedEvidence_of_winnerReplay (messages : ∀ r m, msg r m ∈ D)
    (replay : ∀ t, (issuedSource (paidOrderedData d (offerInputs input f) hb Q) hb Q t).ReachedReplay D) :
    IssuedEvidence (paidOrderedRows (winnerData input d f hb Q) (offerInputs input f) hb Q)
      Q sites back inside := by
  apply issuedEvidence_of_prefixMask input (winnerData input d f hb Q) f hb Q sites back inside messages
  intro t
  rw [winnerSource,winnerAccepted]
  exact (replay t).prefixMask

#print axioms winnerSource
#print axioms winnerAccepted
#print axioms issuedEvidence_of_winnerReplay
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
