import Uniform2752NonceWinnerDraw
import Uniform2752NonceMarkedPair

/-! NonceWinnerRelease2752. -/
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

open Short2755.Primary.RootGame.FitsCert (P)
section
variable (d : DirectData (Member F T a D R)) (hb : Bank.book ⊆ D)
    (Q : ℕ) (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)
    (inside : trialSites a Q ⊆ D) {E : Type}
    (u : PoolReadout (installedDraw (directRows d hb) Q sites back) a sites E)

def ChainReleaseLocal : Prop :=
  let rs := directRows d hb
  let B := installedDraw rs Q sites back
  let tr := runTrial rs Q sites back inside
  ∀ (y z : carrier rs Q sites × Half × Half) (uy : B.usable y.1) (uz : B.usable z.1)
    (p : P), (u.index y).1 = (u.index z).1 →
    (∀ q ∈ D, Away p q → (tr y).h q = (tr z).h q) →
    let l := cacheMenu rs Q sites back y uy
    let r := cacheMenu rs Q sites back z uz
    ∀ q, (Physical.actualUpper l.keep).chain q → ∀ es, l.upperRelease es q = r.upperRelease es q

theorem cacheLocal_iff_release (ok : DirectAgreement d hb Q sites back inside u) :
    CacheLocal (directRows d hb) Q sites back inside (fun z => (u.index z).1) ↔
      ChainReleaseLocal d hb Q sites back inside u := by
  constructor
  · intro loc
    dsimp only [ChainReleaseLocal]
    intro y z uy uz p eq same q ch es
    exact congrFun (congrArg (fun t => t.2.2) ((loc y z uy uz p eq same).upper q ch)) es
  · intro rel y z uy uz p eq same
    have m := markedMenu d hb Q sites back inside u ok y z uy uz p eq same
    dsimp only at m
    refine ⟨m.point,m.profile,m.cap,m.active,m.picked,?_⟩
    intro q ch
    refine (m.upper q ch).trans (Prod.ext rfl (Prod.ext rfl ?_))
    exact funext (rel y z uy uz p eq same q ch)

theorem ChainReleaseLocal.of_uniform (all : ∀ i j, d.release i = d.release j) :
    ChainReleaseLocal d hb Q sites back inside u := by
  unfold ChainReleaseLocal
  intro rs B tr y z uy uz p eq same l r q ch es
  have e := all (indexAt rs Q sites back ⟨y.1,uy⟩) (indexAt rs Q sites back ⟨z.1,uz⟩)
  exact congrFun (congrFun e es) q

#print axioms cacheLocal_iff_release
#print axioms ChainReleaseLocal.of_uniform
end

variable
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (d : DirectData (Member F T a D R)) (f : OwnerInputs (Member F T a D R))
    (hb : Bank.book ⊆ D) (Q : ℕ)
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)
    (inside : trialSites a Q ⊆ D)

theorem winnerAtDrawOfRelease {E : Type} [Fintype E] [Nonempty R] {keys : ProbComp J}
    (rep : T.Represents keys) (messages : ∀ r m, msg r m ∈ D) :
    let data := paidOrderedData (winnerData input d f hb Q) (offerInputs input f) hb Q
    let rs := directRows data hb
    ∀ (u : PoolReadout (installedDraw rs Q sites back) a sites E),
      DirectAgreement data hb Q sites back inside u →
      ChainReleaseLocal data hb Q sites back inside u →
      AtDraw rs Q sites back inside := by
  intro data rs u agreement rel
  exact winnerAtDrawOfLocal input d f hb Q sites back inside rep messages u agreement
    ((cacheLocal_iff_release data hb Q sites back inside u agreement).mpr rel)

#print axioms winnerAtDrawOfRelease
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
