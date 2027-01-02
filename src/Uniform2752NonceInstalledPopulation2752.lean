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

variable (back : LocalPool (Rows T a (domain a Q) R) (domain a Q) (Q-6) →
      Half → Half → Tables (domain a Q))
    {E : Type} [Fintype E]
    (u : PoolReadout (installedDraw (directRows (inverseOrdered a Q input d f policy) (bank a Q))
      Q (sites a Q) back) a (sites a Q) E)

open Short2755.Windows (floorQ)
open Physical

theorem grid_issue_residuals
    (ε : ℚ)
    (mass :
      let rs := directRows (inverseOrdered a Q input d f policy) (bank a Q)
      let B := installedDraw rs Q (sites a Q) back
      (Fintype.card {o // ¬ B.usable o} : ℚ) = ε * Fintype.card (carrier rs Q (sites a Q))) :
    let data := inverseOrdered a Q input d f policy
    let rs := directRows data (bank a Q)
    let B := installedDraw rs Q (sites a Q) back
    let tr := runTrial rs Q (sites a Q) back (trials a Q)
    let π := Physical.projection PoolReadout.split PoolReadout.identity PoolReadout.shuffle
      PoolReadout.seed (PoolReadout.cover (sites a Q)) PoolReadout.raw u.index (bank a Q)
      (Physical.compute PoolReadout.secret)
    let Kc := Population.places π (marked π (clearIssue tr))
    (∑ o, ∑ i, ∑ j, ind ((tr (o,i,j)).I)) ≤
      ((Fintype.card (carrier rs Q (sites a Q)) : ℚ) * (2^128 * 2^128)) / 2^1500 +
        119808 * floorQ * (∑ o, ∑ i, ∑ j, Kc o i j) ∧
    (∀ ω, 119808 * (∑ i : Half, ∑ j : Half, Kc ω i j) ≤
      (∑ i : Half, ∑ j : Half, drawStars B ω i j) +
      119808 * (∑ i : Half, ∑ j : Half, drawMids B ω i j) +
      3115008 * 2^40 * ((2^128 : ℕ) * (2^128 : ℕ) : ℚ) * ind (¬ B.usable ω)) := by
  intro data rs B tr π Kc
  have issuedEv := inverseIssued a Q input d f policy back
  have agree := inverseAgreement a Q input d f policy back u
  have rank := inverseRankEvidence a Q input d f policy back u
  have upper := inverseUpper a Q input d f policy back u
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
      (Physical.destination PoolReadout.split PoolReadout.identity PoolReadout.shuffle
        PoolReadout.seed (PoolReadout.cover (sites a Q)) PoolReadout.raw u.index)
      PoolReadout.secret u.destinationAt u.secretAt u.commonCoins loc issuedEv
    let copies := runCopy B (fun z => (u.index z).1)
      (Physical.destination PoolReadout.split PoolReadout.identity PoolReadout.shuffle
        PoolReadout.seed (PoolReadout.cover (sites a Q)) PoolReadout.raw u.index)
      (bank a Q) (Physical.compute PoolReadout.secret) tr grid
    exact fun ω => WalkGates.drawCharge_at B π (clearIssue tr) copies ω

theorem grid_population_residuals
    (L : carrier (directRows (inverseOrdered a Q input d f policy) (bank a Q)) Q (sites a Q) →
      Half → Half → Prop)
    (link :
      let rs := directRows (inverseOrdered a Q input d f policy) (bank a Q)
      (∑ o, ∑ i, ∑ j, ind (L o i j)) ≤
        ((Fintype.card (carrier rs Q (sites a Q)) : ℚ) * (2^128 * 2^128)) *
          (6 * ((Q-6 : ℕ) : ℚ) * floorQ^2))
    (ε : ℚ)
    (mass :
      let rs := directRows (inverseOrdered a Q input d f policy) (bank a Q)
      let B := installedDraw rs Q (sites a Q) back
      (Fintype.card {o // ¬ B.usable o} : ℚ) = ε * Fintype.card (carrier rs Q (sites a Q))) :
    let data := inverseOrdered a Q input d f policy
    let rs := directRows data (bank a Q)
    let B := installedDraw rs Q (sites a Q) back
    let tr := runTrial rs Q (sites a Q) back (trials a Q)
    let π := Physical.projection PoolReadout.split PoolReadout.identity PoolReadout.shuffle
      PoolReadout.seed (PoolReadout.cover (sites a Q)) PoolReadout.raw u.index (bank a Q)
      (Physical.compute PoolReadout.secret)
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
        (6 * ((Q-6 : ℕ) : ℚ) * floorQ^2) := by
  have h := grid_issue_residuals a Q input d f policy back u ε mass
  exact ⟨h.1,h.2,link⟩

theorem grid_service_residuals
    (records : Member F T a (domain a Q) R → Half → Half → LinkReadout.Records)
    (cap : Q-6 ≤ 2^127) (ε : ℚ)
    (mass :
      let rs := directRows (inverseOrdered a Q input d f policy) (bank a Q)
      let B := installedDraw rs Q (sites a Q) back
      (Fintype.card {o // ¬ B.usable o} : ℚ) = ε * Fintype.card (carrier rs Q (sites a Q))) :
    let data := inverseOrdered a Q input d f policy
    let rs := directRows data (bank a Q)
    let B := installedDraw rs Q (sites a Q) back
    let tr := runTrial rs Q (sites a Q) back (trials a Q)
    let π := Physical.projection PoolReadout.split PoolReadout.identity PoolReadout.shuffle
      PoolReadout.seed (PoolReadout.cover (sites a Q)) PoolReadout.raw u.index (bank a Q)
      (Physical.compute PoolReadout.secret)
    let Kc := Population.places π (marked π (clearIssue tr))
    (∑ o, ∑ i, ∑ j, ind ((tr (o,i,j)).I)) ≤
      ((Fintype.card (carrier rs Q (sites a Q)) : ℚ) * (2^128 * 2^128)) / 2^1500 +
        119808 * floorQ * (∑ o, ∑ i, ∑ j, Kc o i j) ∧
    (∀ ω, 119808 * (∑ i : Half, ∑ j : Half, Kc ω i j) ≤
      (∑ i : Half, ∑ j : Half, drawStars B ω i j) +
      119808 * (∑ i : Half, ∑ j : Half, drawMids B ω i j) +
      3115008 * 2^40 * ((2^128 : ℕ) * (2^128 : ℕ) : ℚ) * ind (¬ B.usable ω)) ∧
    (∑ o, ∑ i, ∑ j, ind (LinkReadout.Expanded.event
      (plan (compiled rs Q) (sites a Q)) records o i j)) ≤
      ((Fintype.card (carrier rs Q (sites a Q)) : ℚ) * (2^128 * 2^128)) *
        (6 * ((Q-6 : ℕ) : ℚ) * floorQ^2) := by
  have h := grid_issue_residuals a Q input d f policy back u ε mass
  exact ⟨h.1,h.2,LinkReadout.Expanded.bound
    (plan (compiled (directRows (inverseOrdered a Q input d f policy) (bank a Q)) Q) (sites a Q)) records cap⟩

theorem grid_compiled_residuals
    (leaf : Member F T a (domain a Q) R → Half → Half → LinkReadout.LeafRecords)
    (cap : Q-6 ≤ 2^127) (ε : ℚ)
    (mass :
      let rs := directRows (inverseOrdered a Q input d f policy) (bank a Q)
      let B := installedDraw rs Q (sites a Q) back
      (Fintype.card {o // ¬ B.usable o} : ℚ) = ε * Fintype.card (carrier rs Q (sites a Q))) :
    let data := inverseOrdered a Q input d f policy
    let rs := directRows data (bank a Q)
    let B := installedDraw rs Q (sites a Q) back
    let tr := runTrial rs Q (sites a Q) back (trials a Q)
    let π := Physical.projection PoolReadout.split PoolReadout.identity PoolReadout.shuffle
      PoolReadout.seed (PoolReadout.cover (sites a Q)) PoolReadout.raw u.index (bank a Q)
      (Physical.compute PoolReadout.secret)
    let Kc := Population.places π (marked π (clearIssue tr))
    (∑ o, ∑ i, ∑ j, ind ((tr (o,i,j)).I)) ≤
      ((Fintype.card (carrier rs Q (sites a Q)) : ℚ) * (2^128 * 2^128)) / 2^1500 +
        119808 * floorQ * (∑ o, ∑ i, ∑ j, Kc o i j) ∧
    (∀ ω, 119808 * (∑ i : Half, ∑ j : Half, Kc ω i j) ≤
      (∑ i : Half, ∑ j : Half, drawStars B ω i j) +
      119808 * (∑ i : Half, ∑ j : Half, drawMids B ω i j) +
      3115008 * 2^40 * ((2^128 : ℕ) * (2^128 : ℕ) : ℚ) * ind (¬ B.usable ω)) ∧
    (∑ o, ∑ i, ∑ j, ind (LinkReadout.Expanded.event
      (plan (compiled rs Q) (sites a Q)) (linkRecords rs leaf) o i j)) ≤
      ((Fintype.card (carrier rs Q (sites a Q)) : ℚ) * (2^128 * 2^128)) *
        (6 * ((Q-6 : ℕ) : ℚ) * floorQ^2) := by
  exact grid_service_residuals a Q input d f policy back u
    (linkRecords (directRows (inverseOrdered a Q input d f policy) (bank a Q)) leaf) cap ε mass

#print axioms grid_compiled_residuals
#print axioms grid_issue_residuals
#print axioms grid_service_residuals
#print axioms grid_population_residuals
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
