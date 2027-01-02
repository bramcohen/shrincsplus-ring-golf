import Uniform2752NonceWinnerPrior

/-! NonceWinnerPrior2752. -/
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


variable {E : Type} [Fintype E]
    (u : PoolReadout (installedDraw (directRows (winnerOrdered input d f hb Q) hb)
      Q sites back) a sites E)

theorem winnerDrawOfPrior [Nonempty R] {keys : ProbComp J} (rep : T.Represents keys)
    (messages : ∀ r m, msg r m ∈ D)
    (prior : PriorRelease (winnerOrdered input d f hb Q) hb Q sites back inside u) :
    AtDraw (directRows (winnerOrdered input d f hb Q) hb) Q sites back inside := by
  let data := winnerOrdered input d f hb Q
  let F₀ := offerInputs input f
  have agreement := winnerAgreement input d f hb Q sites back inside u messages
  obtain ⟨issued,installed⟩ := winnerEvidence input d f hb Q sites back inside messages
  have offers : InactiveOffers data hb Q sites back inside :=
    orderedInactive data F₀ hb Q sites back inside installed
  exact markedAtDraw data hb Q sites back inside u rep messages agreement
    (orderedRanks data F₀ hb Q sites back inside u agreement offers)
    (launchOfPrior data hb Q sites back inside u messages agreement issued prior)

theorem winnerDrawOfKept [Nonempty R] {keys : ProbComp J} (rep : T.Represents keys)
    (messages : ∀ r m, msg r m ∈ D) (K : PoolReadout.Basis a E → IssueGrant)
    (grant : GrantsOnKept (winnerOrdered input d f hb Q) hb Q sites back inside u K) :
    AtDraw (directRows (winnerOrdered input d f hb Q) hb) Q sites back inside :=
  winnerDrawOfPrior input d f hb Q sites back inside u rep messages
    (priorOfKept (winnerOrdered input d f hb Q) hb Q sites back inside u messages
      (winnerAgreement input d f hb Q sites back inside u messages) K grant)

#print axioms winnerDrawOfPrior
#print axioms winnerDrawOfKept
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
