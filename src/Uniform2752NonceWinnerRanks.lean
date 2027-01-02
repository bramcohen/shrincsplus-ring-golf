import Uniform2752NonceOrderedEvidence
import Uniform2752NonceOfferAgreement
import Uniform2752NonceWinnerRelease

/-! NonceWinnerRanks2752. -/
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


abbrev winnerOrdered := paidOrderedData (winnerData input d f hb Q) (offerInputs input f) hb Q

variable {E : Type} [Fintype E]
    (u : PoolReadout (installedDraw (directRows (winnerOrdered input d f hb Q) hb)
      Q sites back) a sites E)

theorem winnerAgreement (messages : ∀ r m, msg r m ∈ D) :
    DirectAgreement (winnerOrdered input d f hb Q) hb Q sites back inside u :=
  offerAgreement input (winnerOrdered input d f hb Q) f hb Q sites back inside u messages

open Physical in
theorem winnerRankEvidence (messages : ∀ r m, msg r m ∈ D) :
    let data := winnerOrdered input d f hb Q
    let rs := directRows data hb
    RankEvidence rs Q sites back inside
      (A := fun _ : PoolReadout.Basis a E => Tab D) (Aux := fun _ _ => Unit)
      PoolReadout.split PoolReadout.identity PoolReadout.shuffle PoolReadout.seed
      (PoolReadout.cover sites) PoolReadout.raw u.index hb PoolReadout.secret
      (directCache data hb Q sites back inside u
        (winnerAgreement input d f hb Q sites back inside u messages)) := by
  intro data rs
  let F₀ := offerInputs input f
  have agreement := winnerAgreement input d f hb Q sites back inside u messages
  have installed := paidInactiveSuccess input (winnerData input d f hb Q) f hb Q sites back inside
  have inactive : InactiveOffers data hb Q sites back inside :=
    orderedInactive data F₀ hb Q sites back inside installed
  refine ranksOfPhysical rs Q sites back inside
    (A := fun _ : PoolReadout.Basis a E => Tab D) (Aux := fun _ _ => Unit)
    PoolReadout.split PoolReadout.identity PoolReadout.shuffle PoolReadout.seed
    (PoolReadout.cover sites) PoolReadout.raw u.index hb PoolReadout.secret
    u.destinationAt u.secretAt (directCache data hb Q sites back inside u agreement) ?_
  intro z ok p t w offered
  have success : (data.cache t).success p := by
    by_cases live : (data.cache t).active p
    · exact live.1
    · exact inactive z ok p live offered
  exact ⟨success,orderedPhysicalExtract data F₀ hb Q sites back inside z ok p success⟩

theorem winnerDraw [Nonempty R] {keys : ProbComp J} (rep : T.Represents keys)
    (messages : ∀ r m, msg r m ∈ D)
    (rel : ChainReleaseLocal (winnerOrdered input d f hb Q) hb Q sites back inside u) :
    AtDraw (directRows (winnerOrdered input d f hb Q) hb) Q sites back inside :=
  winnerAtDrawOfRelease input d f hb Q sites back inside rep messages u
    (winnerAgreement input d f hb Q sites back inside u messages) rel

theorem winnerUpperRows (policy : History size → Query → Bool)
    (uniform : ∀ t, d.release t = policy) :
    UpperRows (directRows (winnerOrdered input d f hb Q) hb) Q sites back
      (fun z => (u.index z).1) (preBasis PoolReadout.raw (fun _ => policy)) := by
  let data := winnerOrdered input d f hb Q
  let rs := directRows data hb
  apply fromColumns rs Q sites back (fun z => (u.index z).1) hb PoolReadout.raw (fun _ => policy)
  apply beforeSource (directSource data) hb Q sites back (fun z => (u.index z).1)
    PoolReadout.raw (fun _ => policy)
  intro z ok t
  exact ⟨directRaw data hb Q sites back u z ok,uniform t⟩

#print axioms winnerAgreement
#print axioms winnerRankEvidence
#print axioms winnerDraw
#print axioms winnerUpperRows
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
