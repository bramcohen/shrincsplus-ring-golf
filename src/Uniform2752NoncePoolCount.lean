import Uniform2752NoncePoolFields

/-! Count the actual expanded population with the exact fallback mass. See NonceCount2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp
open Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open CappedWriter (Trial size programs)
open Channel Channel.Live
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open _root_.Alias29.Contest (extend footprint)
open _root_.Alias29.U2752.SignerLog (sub)
open Uniform2752.Reader.Program (queryList)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
open Uniform2752.Reader.PM
open _root_.Alias29.Contest (machinePrograms)
open _root_.Alias29.U2752
open _root_.Alias29.U2752.SignerLog.CapIssue (packetKey)
open _root_.Alias29.Images.FieldTree (Node)
open _root_.Alias29.Images.Pk (root merge repeatQ repeats)
open _root_.Alias29.U2754.Images
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)
attribute [local irreducible] _root_.Alias29.U2754.Images.Bank.book
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open _root_.Uniform2752.Reader.Prep (Tags)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)


open Finset
open _root_.Alias29.U2754.Images (request unpackCoefficients install RawTable select gather read_installed)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
namespace SignedRow
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    (rows : Member F T a D R → SignedRow Supplier.Var)
variable [MemberTab (Member F T a D R) D]
    (rules : RawTable → Coins → BaseRules)
    (hb : Bank.book ⊆ D) (Q : ℕ)
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)


open Physical
variable (inside : trialSites a Q ⊆ D) {E : Type} [Fintype E]
    (u : PoolReadout (installedDraw (poolRows rows rules hb) Q sites back) a sites E)

def PoolBounds : Prop :=
    let π := projection (C := fun _ : PoolReadout.Basis a E => Tab D) (R := fun _ _ => Unit)
      PoolReadout.split PoolReadout.identity PoolReadout.shuffle PoolReadout.seed
      (PoolReadout.cover sites) PoolReadout.raw u.index hb (compute PoolReadout.secret)
    let Kc := places π (marked π (clearIssue (runTrial (poolRows rows rules hb) Q sites back inside)))
    (∑ o, ∑ u, ∑ s, ind (((runTrial (poolRows rows rules hb) Q sites back inside) (o,u,s)).I)) ≤
      ((Fintype.card (carrier (poolRows rows rules hb) Q sites) : ℚ) * (2^128 * 2^128)) / 2^1500 +
        119808 * Short2755.Windows.floorQ * (∑ o, ∑ u, ∑ s, Kc o u s) ∧
    119808 * (∑ o, ∑ u, ∑ s, Kc o u s) ≤
      (∑ o, ∑ u, ∑ s, drawStars (installedDraw (poolRows rows rules hb) Q sites back) o u s) +
        119808 * (∑ o, ∑ u, ∑ s, drawMids (installedDraw (poolRows rows rules hb) Q sites back) o u s) +
      3115008 * 2^40 * lostMass F T * ((Fintype.card (carrier (poolRows rows rules hb) Q sites) : ℚ) * (2^128 * 2^128))

variable [Nonempty R] {keys : ProbComp J}

theorem poolPopulation (rep : T.Represents keys) (messages : ∀ r m, msg r m ∈ D)
    (top : ∀ ω i j, scanAt (poolRows rows rules hb) Q sites back ω i j)
    (traceOK : TraceReady rows)
    (data : IssuedEvidence (poolRows rows rules hb) Q sites back inside) :
    PoolBounds rows rules hb Q sites back inside u :=
  grantPopulation (poolInput rows rules) hb Q sites back inside
    (A := fun _ : PoolReadout.Basis a E => Tab D) (Aux := fun _ _ => Unit)
    PoolReadout.split PoolReadout.identity PoolReadout.shuffle PoolReadout.seed
    (PoolReadout.cover sites) PoolReadout.raw u.index messages top PoolReadout.secret
    u.destinationAt u.secretAt u.commonCoins (fun b => (baseRules rules b).release)
    (poolFields rows rules hb Q sites back u traceOK) data (lostMass F T)
    (unusableMass (poolRows rows rules hb) Q sites back rep)

#print axioms poolPopulation
end SignedRow

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
