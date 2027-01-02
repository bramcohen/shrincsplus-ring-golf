import ReaderInstalledWalkGates2752
import ReaderPopulationConcrete2752
import ReaderLinkInstalledWitness2752
import ReaderPopulationUndo2752
import ReaderLinkCompiled2752
import Uniform2752NonceCounted
import Uniform2752NonceCacheGrid

/-! Uniform2752NonceInstalledPopulation2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open CappedWriter (size programs)
open Channel Channel.Live Uniform2752.Reader.PM
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg Coins)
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
open _root_.Uniform2752.Reader.Prep.Measure.Snapshot (undoKeep undo_prefixMask)
open PopulationScope (domain bank sites trials messages)

variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} (a : Adversary size) (Q : ℕ) {R : Type} [Fintype R]
    [MemberTab (Member F T a (domain a Q) R) (domain a Q)]
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (d : DirectData (Member F T a (domain a Q) R))
    (f : OwnerInputs (Member F T a (domain a Q) R))

variable (policy : RawTable → Coins → History size → Query → Bool)

section
variable (W : DirectData (Member F T a (domain a Q) R))
variable (back : LocalPool (Rows T a (domain a Q) R) (domain a Q) (Q-6) →
      Half → Half → Tables (domain a Q))
    {E : Type} [Fintype E]
    (u : PoolReadout (installedDraw (directRows W (bank a Q))
      Q (sites a Q) back) a (sites a Q) E)

open Short2755.Windows (floorQ)
open Physical

abbrev MassAt (ε : ℚ) : Prop :=
  let rs := directRows W (bank a Q)
  let B := installedDraw rs Q (sites a Q) back
  (Fintype.card {o // ¬ B.usable o} : ℚ) = ε * Fintype.card (carrier rs Q (sites a Q))

abbrev ResidualsAt
    (L : carrier (directRows W (bank a Q)) Q (sites a Q) →
      Half → Half → Prop) : Prop :=
    let data := W
    let rs := directRows data (bank a Q)
    let B := installedDraw rs Q (sites a Q) back
    let tr := runTrial rs Q (sites a Q) back (trials a Q)
    let π := _root_.Uniform2752.Reader.PM.projection PoolReadout.split PoolReadout.identity PoolReadout.shuffle
      PoolReadout.seed (PoolReadout.cover (sites a Q)) PoolReadout.raw u.index (bank a Q)
      (compute PoolReadout.secret)
    let Kc := Population.places π (marked π (clearIssue tr))
    (∑ o, ∑ i, ∑ j, ind ((tr (o,i,j)).I)) ≤
      ((Fintype.card (carrier rs Q (sites a Q)) : ℚ) * (2^128 * 2^128)) / 2^1500 +
        119808 * floorQ * (∑ o, ∑ i, ∑ j, Kc o i j) ∧
    (∀ ω, 119808 * (∑ i : Half, ∑ j : Half, Kc ω i j) ≤
      (∑ i : Half, ∑ j : Half, drawStars B ω i j) +
      119808 * (∑ i : Half, ∑ j : Half, drawMids B ω i j) +
      3115008 * 2^40 * ((2^128 : ℕ) * (2^128 : ℕ) : ℚ) * ind (¬ B.usable ω)) ∧
    (∑ o, ∑ i, ∑ j, ind (L o i j)) ≤
      ((Fintype.card (carrier rs Q (sites a Q)) : ℚ) * (2^128 * 2^128)) *
        (6 * ((Q-6 : ℕ) : ℚ) * floorQ^2)

theorem issue_at (O : OrderedEvidence a Q policy W back u)
    (ε : ℚ)
    (mass : MassAt a Q W back ε) :
    let data := W
    let rs := directRows data (bank a Q)
    let B := installedDraw rs Q (sites a Q) back
    let tr := runTrial rs Q (sites a Q) back (trials a Q)
    let π := _root_.Uniform2752.Reader.PM.projection PoolReadout.split PoolReadout.identity PoolReadout.shuffle
      PoolReadout.seed (PoolReadout.cover (sites a Q)) PoolReadout.raw u.index (bank a Q)
      (compute PoolReadout.secret)
    let Kc := Population.places π (marked π (clearIssue tr))
    (∑ o, ∑ i, ∑ j, ind ((tr (o,i,j)).I)) ≤
      ((Fintype.card (carrier rs Q (sites a Q)) : ℚ) * (2^128 * 2^128)) / 2^1500 +
        119808 * floorQ * (∑ o, ∑ i, ∑ j, Kc o i j) ∧
    (∀ ω, 119808 * (∑ i : Half, ∑ j : Half, Kc ω i j) ≤
      (∑ i : Half, ∑ j : Half, drawStars B ω i j) +
      119808 * (∑ i : Half, ∑ j : Half, drawMids B ω i j) +
      3115008 * 2^40 * ((2^128 : ℕ) * (2^128 : ℕ) : ℚ) * ind (¬ B.usable ω)) := by
  intro data rs B tr π Kc
  have issuedEv := O.issued
  have agree := O.agreement
  have rank := O.rank
  have upper := O.upper
  let basis := preBasis PoolReadout.raw
    (fun c : PoolReadout.Basis a E => policy (PoolReadout.raw c) (PoolReadout.tape c))
  let ev := directCache data (bank a Q) Q (sites a Q) back (trials a Q) u agree
  refine ⟨?_,?_⟩
  · exact (countedPopulation rs Q (sites a Q) back (trials a Q)
      PoolReadout.split PoolReadout.identity PoolReadout.shuffle PoolReadout.seed
      (PoolReadout.cover (sites a Q)) PoolReadout.raw u.index (bank a Q)
      (messages a Q) (directScan data (bank a Q) Q (sites a Q) back)
      PoolReadout.secret u.destinationAt u.secretAt u.commonCoins
      basis upper ev rank issuedEv ε mass).1
  · let loc := cacheOfSupplier rs Q (sites a Q) back (trials a Q)
      (fun z => (u.index z).1) basis (bank a Q) upper ev
    let grid := cacheGrid rs Q (sites a Q) back (trials a Q)
      (fun z => (u.index z).1) (bank a Q) (messages a Q)
      (directScan data (bank a Q) Q (sites a Q) back)
      (_root_.Uniform2752.Reader.PM.destination PoolReadout.split PoolReadout.identity PoolReadout.shuffle
        PoolReadout.seed (PoolReadout.cover (sites a Q)) PoolReadout.raw u.index)
      PoolReadout.secret u.destinationAt u.secretAt u.commonCoins loc issuedEv
    let copies := runCopy B (fun z => (u.index z).1)
      (_root_.Uniform2752.Reader.PM.destination PoolReadout.split PoolReadout.identity PoolReadout.shuffle
        PoolReadout.seed (PoolReadout.cover (sites a Q)) PoolReadout.raw u.index)
      (bank a Q) (compute PoolReadout.secret) tr grid
    exact fun ω => WalkGates.drawCharge_at B π (clearIssue tr) copies ω


theorem combined_at {K : Type} (O : OrderedEvidence a Q policy W back u)
    (service : carrier (directRows W (bank a Q)) Q (sites a Q) → Service size K)
    (paid : {w // (installedDraw (directRows W (bank a Q)) Q (sites a Q) back).usable w} →
      Half → Half → LinkReadout.Records)
    (cap : Q-6 ≤ 2^127) (ε : ℚ) (mass : MassAt a Q W back ε) :
    ResidualsAt a Q W back u
      (fun w i j => LinkReadout.Exposure.shared (Q := Q) u service paid (w,i,j)) := by
  have h := issue_at a Q policy W back u O ε mass
  exact ⟨h.1,h.2,LinkReadout.Exposure.shared_population (Q := Q) u service paid cap⟩

#print axioms issue_at
#print axioms combined_at
end

variable (back : LocalPool (Rows T a (domain a Q) R) (domain a Q) (Q-6) →
      Half → Half → Tables (domain a Q))
    {E : Type} [Fintype E]
    (u : PoolReadout (installedDraw (directRows (inverseOrdered a Q input d f policy) (bank a Q))
      Q (sites a Q) back) a (sites a Q) E)

open Short2755.Windows (floorQ)
open Physical

abbrev GridMass := MassAt a Q (inverseOrdered a Q input d f policy) back

abbrev GridResiduals := ResidualsAt a Q (inverseOrdered a Q input d f policy) back u

theorem grid_issue_residuals
    (ε : ℚ)
    (mass : GridMass a Q input d f policy back ε) :
    let data := inverseOrdered a Q input d f policy
    let rs := directRows data (bank a Q)
    let B := installedDraw rs Q (sites a Q) back
    let tr := runTrial rs Q (sites a Q) back (trials a Q)
    let π := _root_.Uniform2752.Reader.PM.projection PoolReadout.split PoolReadout.identity PoolReadout.shuffle
      PoolReadout.seed (PoolReadout.cover (sites a Q)) PoolReadout.raw u.index (bank a Q)
      (compute PoolReadout.secret)
    let Kc := Population.places π (marked π (clearIssue tr))
    (∑ o, ∑ i, ∑ j, ind ((tr (o,i,j)).I)) ≤
      ((Fintype.card (carrier rs Q (sites a Q)) : ℚ) * (2^128 * 2^128)) / 2^1500 +
        119808 * floorQ * (∑ o, ∑ i, ∑ j, Kc o i j) ∧
    (∀ ω, 119808 * (∑ i : Half, ∑ j : Half, Kc ω i j) ≤
      (∑ i : Half, ∑ j : Half, drawStars B ω i j) +
      119808 * (∑ i : Half, ∑ j : Half, drawMids B ω i j) +
      3115008 * 2^40 * ((2^128 : ℕ) * (2^128 : ℕ) : ℚ) * ind (¬ B.usable ω)) := by
  exact issue_at a Q policy _ back u
    (orderedEvidence_of_eq a Q input d f policy _ back rfl u) ε mass

theorem grid_population_residuals
    (L : carrier (directRows (inverseOrdered a Q input d f policy) (bank a Q)) Q (sites a Q) →
      Half → Half → Prop)
    (link :
      let rs := directRows (inverseOrdered a Q input d f policy) (bank a Q)
      (∑ o, ∑ i, ∑ j, ind (L o i j)) ≤
        ((Fintype.card (carrier rs Q (sites a Q)) : ℚ) * (2^128 * 2^128)) *
          (6 * ((Q-6 : ℕ) : ℚ) * floorQ^2))
    (ε : ℚ)
    (mass : GridMass a Q input d f policy back ε) :
    GridResiduals a Q input d f policy back u L := by
  have h := grid_issue_residuals a Q input d f policy back u ε mass
  exact ⟨h.1,h.2,link⟩

theorem grid_service_residuals
    (records : Member F T a (domain a Q) R → Half → Half → LinkReadout.Records)
    (cap : Q-6 ≤ 2^127) (ε : ℚ)
    (mass : GridMass a Q input d f policy back ε) :
    let rs := directRows (inverseOrdered a Q input d f policy) (bank a Q)
    GridResiduals a Q input d f policy back u
      (LinkReadout.Expanded.event (plan (compiled rs Q) (sites a Q)) records) := by
  have h := grid_issue_residuals a Q input d f policy back u ε mass
  exact ⟨h.1,h.2,LinkReadout.Expanded.bound
    (plan (compiled (directRows (inverseOrdered a Q input d f policy) (bank a Q)) Q) (sites a Q)) records cap⟩

theorem grid_compiled_residuals
    (leaf : Member F T a (domain a Q) R → Half → Half → LinkReadout.LeafRecords)
    (cap : Q-6 ≤ 2^127) (ε : ℚ)
    (mass : GridMass a Q input d f policy back ε) :
    let rs := directRows (inverseOrdered a Q input d f policy) (bank a Q)
    GridResiduals a Q input d f policy back u
      (LinkReadout.Expanded.event (plan (compiled rs Q) (sites a Q)) (linkRecords rs leaf)) := by
  exact grid_service_residuals a Q input d f policy back u
    (linkRecords (directRows (inverseOrdered a Q input d f policy) (bank a Q)) leaf) cap ε mass

#print axioms grid_compiled_residuals
#print axioms grid_issue_residuals
#print axioms grid_service_residuals
#print axioms grid_population_residuals
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed

namespace Uniform2752.Reader.ConcretePopulation
open Finset ShrincsGolf
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (usable)
open _root_.Alias29.U2752 (legacy2752)
open _root_.Uniform2752.Reader.Prep (Draw)
open _root_.Uniform2752.Reuse.Mask (productFail L2752 W2752)
open _root_.Uniform2752.Reuse.Mask.LogRows (Ut₀ Us₀ Ub₀ Uo₀)
open _root_.Uniform2752.Reader.PaidCylinder (paidBase)
open _root_.Uniform2752.Reader.ForwardLeaves (forwardLeaves tagInputs2752)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge (PhysicalTag)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
open scoped Classical
noncomputable section

namespace ConcretePopulationSpec
variable {a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes} {Q : ℕ}
  {input : ShrincsGolf.Input legacy2752.sizes .sign}
  {sel : (forwardLeaves (domain a Q) (bank a Q)
      (paidBase (bank a Q) input)).2.2.LiveLeaf
    (fun k => usable (productFail (L2752 (domain a Q))
      (W2752 (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
        (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
        (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
        (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input))) k)) → Draw}
  {panels : (tagInputs2752 (domain a Q)
      (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input)) (bank a Q)
      (paidBase (bank a Q) input) sel).T.B →
    PhysicalTag _root_.Alias29.U2752.SignerLog.sub.sizes Empty}
  (S : ConcretePopulationSpec a Q input sel panels)


open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ind Run)
open Short2755.Windows (floorQ)
open LinkReadout
open _root_.Alias29.Images
set_option synthInstance.maxSize 35000
open Uniform2754.Compiler
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease (past)
open Exposure


open _root_.Alias29.U2754.Images (RawTable)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.CappedWriter (size)

variable (policy : RawTable → Coins → History size → Query → Bool)

theorem grid_population_residuals
    (O : letI := S.memberTab
         OrderedEvidence a Q policy S.d S.back S.readout)
    (cap : Q-6 ≤ 2^127) :
    letI := S.memberTab
    ResidualsAt a Q S.d S.back S.readout S.exteriorL := by
  letI := S.memberTab
  exact combined_at a Q policy S.d S.back S.readout O S.exteriorService S.paidAt cap _ S.count

theorem grid_of_ordered (d : DirectData S.LinkMember) (f : OwnerInputs S.LinkMember)
    (same : letI := S.memberTab
            S.d = inverseOrdered a Q input d f policy)
    (cap : Q-6 ≤ 2^127) :
    letI := S.memberTab
    ResidualsAt a Q S.d S.back S.readout S.exteriorL :=
  S.grid_population_residuals policy (S.orderedEvidence d f policy same) cap

#print axioms grid_population_residuals
#print axioms grid_of_ordered
end ConcretePopulationSpec
end
end Uniform2752.Reader.ConcretePopulation
