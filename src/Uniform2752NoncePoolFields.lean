import Uniform2752NoncePoolScope
import Uniform2752NonceGrantCount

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

section
structure BaseRules where
  profile : P → Fin 3
  cap : ℕ → ℕ
  release : History size → Query → Bool

namespace SignedRow
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    (rows : Member F T a D R → SignedRow Supplier.Var)
variable [MemberTab (Member F T a D R) D]
    (rules : RawTable → Coins → BaseRules)
    (hb : Bank.book ⊆ D) (Q : ℕ)
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)


def poolInput (t : Member F T a D R) : MenuSource :=
  let k := rules t.val.2.1.1 (coinAt T a D R t.val)
  { cache := (ordinaryVector rows t).reads.requests.cache
    profile := k.profile
    cap := k.cap
    hide := grantHide k.profile k.cap (ordinaryHash t)
    row := rows t
    raw := t.val.2.1.1
    release := k.release }

def poolRows := sourceRows (grantSource (poolInput rows rules)) hb

def TraceReady : Prop :=
  ∀ t p, (ordinaryVector rows t).reads.requests.cache.active p →
    Certified (ordinaryVector rows t) p

open PoolReadout (Basis raw tape)
def baseRules {E : Type} (b : Basis a E) := rules (raw b) (tape b)

theorem memberTape (z : carrier rows Q sites × Half × Half)
    (ok : (installedDraw rows Q sites back).usable z.1) :
    coinAt T a D R (indexAt rows Q sites back ⟨z.1,ok⟩).val =
      (installedDraw rows Q sites back).coins z.1 := rfl

def poolFields {E : Type}
    (u : PoolReadout (installedDraw (poolRows rows rules hb) Q sites back) a sites E)
    (traceOK : TraceReady rows) :
    GrantData (poolInput rows rules) hb Q sites back (fun z => (u.index z).1)
      raw (fun b => (baseRules rules b).release) where
  profile b := (baseRules rules b).profile
  cap b := (baseRules rules b).cap
  trace := traceOK
  fields := by
    intro z ok
    let rs := poolRows rows rules hb
    let t := indexAt rs Q sites back ⟨z.1,ok⟩
    let b := (u.index z).1
    have r : t.val.2.1.1 = raw b := memberRaw rs Q sites back u z ok
    have c : coinAt T a D R t.val = tape b :=
      (memberTape rs Q sites back z ok).trans (u.tapeAt z)
    have e : rules t.val.2.1.1 (coinAt T a D R t.val) = baseRules rules b := by
      rw [r,c]
      rfl
    exact ⟨r,congrArg BaseRules.release e,congrArg BaseRules.profile e,congrArg BaseRules.cap e⟩

#print axioms memberTape
#print axioms poolFields
end SignedRow
end

section
namespace SignedRow
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    (rows : Member F T a D R → SignedRow Supplier.Var)
    (rules : RawTable → Coins → BaseRules)
    (hb : Bank.book ⊆ D) (Q : ℕ)
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)
variable [MemberTab (Member F T a D R) D]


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
    (data : PriorEvidence (poolRows rows rules hb) Q sites back inside) :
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

section
namespace SignedRow
open PopulationScope
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] [Nonempty R]
    {keys : ProbComp J} (Q : ℕ)
    (rows : Member F T a (domain a Q) R → SignedRow Supplier.Var)
    (rules : RawTable → Coins → BaseRules)
variable [MemberTab (Member F T a (domain a Q) R) (domain a Q)]

abbrev scopedRows := poolRows rows rules (bank a Q)
abbrev scopedPlan := plan (compiled (scopedRows Q rows rules) Q) (sites a Q)

theorem completePopulation (rep : T.Represents keys)
    (room : Room (scopedRows Q rows rules) Q (sites a Q)) (traceOK : TraceReady rows) :
    ∃ (b : LocalPool (Rows T a (domain a Q) R) (domain a Q) (Q-6) → Half → Half → Tables (domain a Q))
      (u : PoolReadout (installedDraw (scopedRows Q rows rules) Q (sites a Q) b)
        a (sites a Q) (Replicas (scopedRows Q rows rules) Q (sites a Q))),
      (∀ ω i j, scanAt (scopedRows Q rows rules) Q (sites a Q) b ω i j) →
      PriorEvidence (scopedRows Q rows rules) Q (sites a Q) b (trials a Q) →
      PoolBounds rows rules (bank a Q) Q (sites a Q) b (trials a Q) u := by
  obtain ⟨b,⟨u⟩⟩ := poolReadout (scopedRows Q rows rules) Q (sites a Q) room
  exact ⟨b,u,fun top prior => poolPopulation rows rules (bank a Q) Q (sites a Q) b
    (trials a Q) u rep (messages a Q) top traceOK prior⟩

theorem roomOfColumn (law : ColumnLaw (scopedPlan Q rows rules)
    (coinAt T a (domain a Q) R) (originalAt T a (domain a Q) R installationSeed (sites a Q))) :
    Room (scopedRows Q rows rules) Q (sites a Q) := law.room (Q-6)

#print axioms completePopulation
#print axioms roomOfColumn
end SignedRow
end

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
