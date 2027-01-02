import Uniform2752NonceWinnerEvidence
import Uniform2752NonceCacheGrid
import Uniform2752NonceSupplier

/-! NonceWinnerDraw2752. -/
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

theorem winnerAtDrawOfLocal {E : Type} [Fintype E] [Nonempty R] {keys : ProbComp J}
    (rep : T.Represents keys) (messages : ∀ r m, msg r m ∈ D) :
    let data := paidOrderedData (winnerData input d f hb Q) (offerInputs input f) hb Q
    let rs := directRows data hb
    ∀ (u : PoolReadout (installedDraw rs Q sites back) a sites E),
      DirectAgreement data hb Q sites back inside u →
      CacheLocal rs Q sites back inside (fun z => (u.index z).1) →
      AtDraw rs Q sites back inside := by
  intro data rs u agreement loc
  obtain ⟨issued,installed⟩ := winnerEvidence input d f hb Q sites back inside messages
  let ev := directCache data hb Q sites back inside u agreement
  have grid : ReadoutGrid rs Q sites back inside hb u :=
    cacheGrid rs Q sites back inside (fun z => (u.index z).1) hb messages
      (directScan data hb Q sites back)
      (_root_.Uniform2752.Reader.PM.destination PoolReadout.split PoolReadout.identity PoolReadout.shuffle
        PoolReadout.seed (PoolReadout.cover sites) PoolReadout.raw u.index)
      PoolReadout.secret u.destinationAt u.secretAt u.commonCoins loc issued
  have offers : InactiveOffers data hb Q sites back inside :=
    orderedInactive data (offerInputs input f) hb Q sites back inside installed
  have links : ReadoutRanks rs Q sites back inside hb u ev :=
    orderedRanks data (offerInputs input f) hb Q sites back inside u agreement offers
  exact atReadout rs Q sites back inside hb u rep ev links grid

theorem winnerAtDraw {E : Type} [Fintype E] [Nonempty R] {keys : ProbComp J}
    (rep : T.Represents keys) (messages : ∀ r m, msg r m ∈ D) :
    let data := paidOrderedData (winnerData input d f hb Q) (offerInputs input f) hb Q
    let rs := directRows data hb
    ∀ (u : PoolReadout (installedDraw rs Q sites back) a sites E)
      (basis : UpperBasis (PoolReadout.Basis a E)),
      DirectAgreement data hb Q sites back inside u →
      UpperRows rs Q sites back (fun z => (u.index z).1) basis →
      AtDraw rs Q sites back inside := by
  intro data rs u basis agreement origin
  let ev := directCache data hb Q sites back inside u agreement
  exact winnerAtDrawOfLocal input d f hb Q sites back inside rep messages u agreement
    (cacheOfSupplier rs Q sites back inside (fun z => (u.index z).1) basis hb origin ev)

#print axioms winnerAtDrawOfLocal
#print axioms winnerAtDraw
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
