import Uniform2752NonceOwnerMarked

/-! See ReaderOwnerRanks2752. -/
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

namespace SignedRow
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    (d : DirectData (Member F T a D R)) (f : OwnerInputs (Member F T a D R))
    (hb : Bank.book ⊆ D) (Q : ℕ)
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)
    (inside : trialSites a Q ⊆ D) {E : Type}
variable [MemberTab (Member F T a D R) D]

open Short2755.Primary.RootGame.FitsCert (P)
variable (u : PoolReadout (installedDraw (paidOrderedRows d f hb Q) Q sites back) a sites E)

theorem orderedAfterCatalog :
    orderedData (paidOrderedData d f hb Q) f = paidOrderedData d f hb Q := rfl

def PaidInactiveSuccess : Prop :=
  let rs := paidOrderedRows d f hb Q
  ∀ (z : carrier rs Q sites × Half × Half)
    (ok : (installedDraw rs Q sites back).usable z.1) (p : P),
    let t := indexAt rs Q sites back ⟨z.1,ok⟩
    let w := runTrial rs Q sites back inside z
    ¬ (rs t).menu.active p → Offered w.sk w.h p →
      ∃ r, _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.observed p (Count.physicalZeros w.sk w.h p) w.h
        (f.start t p) (f.higher t p) = some r

theorem paidOrderedDraw [Fintype E] [Nonempty R] {keys : ProbComp J}
    (rep : T.Represents keys) (messages : ∀ r m, msg r m ∈ D)
    (agreement : DirectAgreement (paidOrderedData d f hb Q) hb Q sites back inside u)
    (installed : PaidInactiveSuccess d f hb Q sites back inside)
    (h : PaidOrderedInputs d f hb Q sites back inside u) :
    AtDraw (paidOrderedRows d f hb Q) Q sites back inside := by
  have offers : InactiveOffers (paidOrderedData d f hb Q) hb Q sites back inside :=
    orderedInactive (paidOrderedData d f hb Q) f hb Q sites back inside installed
  exact paidOrderedAtDraw d f hb Q sites back inside u rep messages agreement
    (orderedRanks (paidOrderedData d f hb Q) f hb Q sites back inside u agreement offers) h

#print axioms orderedAfterCatalog
#print axioms paidOrderedDraw
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
