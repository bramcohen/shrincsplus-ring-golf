import ReaderPopulationConcrete2752
import ReaderSeededPopulation2752
import Uniform2752NonceTapePolicy

/-! Seed-refined source counts and inverse evidence on one installed population. -/
namespace Uniform2752.Reader.ConcreteKernel.InstalledPosterior
open ShrincsGolf Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite
open _root_.Alias29.U2752 (SignerLog legacy2752 images2752)
open _root_.Alias29.U2754.Images (Bank RawTable)
open _root_.Uniform2752.Reader.ConcretePopulation (ConcretePopulationSpec)
open _root_.Uniform2752.Reader.ConcretePopulation.ConcretePopulationSpec (installedPopulation)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.CappedWriter (size)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (bank sites)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
open scoped Classical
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

#print axioms seededInversePopulation
#print axioms seededInverseEvidence

end
end Uniform2752.Reader.ConcreteKernel.InstalledPosterior
