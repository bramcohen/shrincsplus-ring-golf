import Uniform2752NonceWinnerInstallation
import Uniform2752NonceReachedTransfer

/-! NonceWinnerEvidence2752. -/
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

theorem reachedReplay_offer (t : Member F T a D R) :
    (issuedSource (paidOrderedData d (offerInputs input f) hb Q) hb Q t).ReachedReplay D := by
  unfold paidOrderedData
  rw [issuedSource_unchangedBy]
  let F₀ := offerInputs input f
  have start : ReachedStart d F₀ hb Q t := reachedStart_offer input d F₀ hb Q t
  exact (orderedObservation d F₀ hb Q t start).replay hb
    (directFixed (orderedData d F₀) hb Q t) rfl

theorem issuedEvidence_winner (messages : ∀ r m, msg r m ∈ D) :
    IssuedEvidence (paidOrderedRows (winnerData input d f hb Q) (offerInputs input f) hb Q)
      Q sites back inside :=
  issuedEvidence_of_winnerReplay input d f hb Q sites back inside messages
    (reachedReplay_offer input d f hb Q)

theorem winnerEvidence (messages : ∀ r m, msg r m ∈ D) :
    IssuedEvidence (paidOrderedRows (winnerData input d f hb Q) (offerInputs input f) hb Q)
      Q sites back inside ∧
    PaidInactiveSuccess (winnerData input d f hb Q) (offerInputs input f) hb Q sites back inside :=
  ⟨issuedEvidence_winner input d f hb Q sites back inside messages,
   paidInactiveSuccess input (winnerData input d f hb Q) f hb Q sites back inside⟩

#print axioms reachedReplay_offer
#print axioms issuedEvidence_winner
#print axioms winnerEvidence
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
