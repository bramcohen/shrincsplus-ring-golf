import ReaderPopulationConcrete2752
import ReaderSeededPopulation2752
import Uniform2752NonceInstalledPopulation2752
import Uniform2752NonceTapePolicy

/-! Seed-refined source counts and inverse evidence on one installed population. -/
namespace Uniform2752.Reader.ConcreteKernel.InstalledPosterior
open ShrincsGolf Uniform2754.Compiler
open Uniform2752.Reader.PM (projection)
open Uniform2754.Menu.Transport.QueueSite
open _root_.Alias29.U2752 (SignerLog legacy2752 images2752)
open _root_.Alias29.U2754.Images (Bank RawTable)
open _root_.Uniform2752.Reader.ConcretePopulation (ConcretePopulationSpec)
open _root_.Uniform2752.Reader.ConcretePopulation.ConcretePopulationSpec (F installedPopulation)
open Short2755.Windows (floorQ)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge (lostMass)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ind)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.CappedWriter (size)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population (places)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
  (marked clearIssue drawStars drawMids)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (bank sites trials)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 220000
attribute [local irreducible] Bank.book

variable (a : Adversary SignerLog.sub.sizes) (Q : ℕ) (input : Input legacy2752.sizes .sign)
  (desks : (seededTags a Q input).B → Uniform2754.Compiler.Tape.ReaderService.Desk images2752.sizes)
  (b₀ : (seededTags a Q input).B)
  (d : DirectData (SeededMember a Q input)) (f : OwnerInputs (SeededMember a Q input))
  (menu : Menu Supplier.Var) (point : PointOwner)
  (policy : RawTable → Coins → History size → Query → Bool)
  (complete : SignerLog.sub.Completeness)

def seededInversePopulation :
    ConcretePopulationSpec a Q input (seededSelector a Q input) (seededPanels a Q input desks) := by
  letI := seededMemberTab a Q input
  let base := seededPinnedData a Q input desks b₀ d menu
  let offers := pinnedReads f
  let old := seededInstalledRows a Q input desks b₀ d f menu point complete
  let inverse := inverseOrdered a Q input base offers policy
  refine installedPopulation { old with d := inverse, orderedRoom := ?_ }
  exact roomWithTapePolicyAndAccepted base (offerInputs input offers) (bank a Q) Q (sites a Q)
    policy (undoData a Q input (withTapePolicy base policy) offers).accepted old.orderedRoom

theorem seededInverseEvidence :
    let S := seededInversePopulation a Q input desks b₀ d f menu point policy complete
    letI := S.memberTab
    OrderedEvidence a Q policy S.d S.back S.readout := by
  intro S
  exact S.orderedEvidence (seededPinnedData a Q input desks b₀ d menu) (pinnedReads f) policy rfl

/-- The launch and pointwise marker bounds use the seeded population's own readout. -/
theorem seededInverseIssueResiduals :
    let S := seededInversePopulation a Q input desks b₀ d f menu point policy complete
    letI := S.memberTab
    let tr := runTrial S.rows Q (sites a Q) S.back (trials a Q)
    let π := projection PoolReadout.split PoolReadout.identity PoolReadout.shuffle
      PoolReadout.seed (PoolReadout.cover (sites a Q)) PoolReadout.raw S.readout.index
      (bank a Q) (Physical.compute PoolReadout.secret)
    let Kc := places π (marked π (clearIssue tr))
    (∑ ω, ∑ i, ∑ j, ind ((tr (ω, i, j)).I)) ≤
      ((Fintype.card (S.P.space (Q - 6)) : ℚ) * (2 ^ 128 * 2 ^ 128)) / 2 ^ 1500 +
        119808 * floorQ * (∑ ω, ∑ i, ∑ j, Kc ω i j) ∧
    (∀ ω, 119808 * (∑ i : Half, ∑ j : Half, Kc ω i j) ≤
      (∑ i : Half, ∑ j : Half, drawStars S.B ω i j) +
      119808 * (∑ i : Half, ∑ j : Half, drawMids S.B ω i j) +
      3115008 * 2 ^ 40 * ((2 ^ 128 : ℕ) * (2 ^ 128) : ℚ) * ind (¬ S.B.usable ω)) := by
  intro S
  letI := S.memberTab
  exact grid_issue_residuals a Q input (seededPinnedData a Q input desks b₀ d menu)
    (pinnedReads f) policy S.back S.readout (lostMass (F a Q input) (seededTags a Q input)) S.count

theorem seededInverseResiduals :
    let S := seededInversePopulation a Q input desks b₀ d f menu point policy complete
    letI := S.memberTab
    ∀ (L : S.P.space (Q - 6) → Half → Half → Prop),
      (∑ ω, ∑ i, ∑ j, ind (L ω i j)) ≤
        ((Fintype.card (S.P.space (Q - 6)) : ℚ) * (2 ^ 128 * 2 ^ 128)) *
          (6 * (Q - 6 : ℕ) * floorQ ^ 2) →
      GridResiduals a Q input (seededPinnedData a Q input desks b₀ d menu)
        (pinnedReads f) policy S.back S.readout L := by
  intro S _ L link
  letI := S.memberTab
  exact grid_population_residuals a Q input (seededPinnedData a Q input desks b₀ d menu)
    (pinnedReads f) policy S.back S.readout L link
    (lostMass (F a Q input) (seededTags a Q input)) S.count

#print axioms seededInversePopulation
#print axioms seededInverseEvidence
#print axioms seededInverseIssueResiduals
#print axioms seededInverseResiduals

end
end Uniform2752.Reader.ConcreteKernel.InstalledPosterior
