import ReaderSeededReceiptComparison2752
import ReaderSharedAtDraw2752

/-! Use the shared catalog with the population's own fallback and readout. -/
namespace Uniform2752.Reader.ConcreteKernel.InstalledPosterior
open ShrincsGolf Uniform2754.Compiler
open _root_.Alias29.U2752 (SignerLog legacy2752 images2752)
open _root_.Alias29.U2754.Images (RawTable)
open _root_.Uniform2752.Reader.ConcretePopulation.ConcretePopulationSpec (tg)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed (Menu)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.Supplier (Var)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (bank domain messages sites trials)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
  (AtDraw ChainReleaseLocal DirectData IssuedEvidence OwnerInputs PointOwner pinnedReads sharedAtDrawOfRelease
   sharedData sharedRelease_of_tape)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (Tp)
open CappedWriter (size)
open Channel
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 27000
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000

variable (a : Adversary SignerLog.sub.sizes) (Q : ℕ) (input : Input legacy2752.sizes .sign)
    (desks : (seededTags a Q input).B → Uniform2754.Compiler.Tape.ReaderService.Desk images2752.sizes)
    (b₀ : (seededTags a Q input).B)
    (d : DirectData (SeededMember a Q input)) (f : OwnerInputs (SeededMember a Q input))
    (menu : Menu Var) (point : PointOwner) (complete : SignerLog.sub.Completeness)

def seededSharedPopulation :=
  letI := seededMemberTab a Q input
  { seededPopulation a Q input desks b₀ d f menu point complete with
    d := sharedData input (seededPinnedData a Q input desks b₀ d menu) (pinnedReads f)
      (bank a Q) Q (seededPaidTag a Q input b₀) (seededPaidAccepted a Q input)
    orderedRoom := seededSharedRoom a Q input b₀ desks d f menu point }

theorem seededSharedPopulation_issued :
    let S := seededSharedPopulation a Q input desks b₀ d f menu point complete
    letI := S.memberTab
    IssuedEvidence S.rows Q (sites a Q) S.back (trials a Q) :=
  let S := seededSharedPopulation a Q input desks b₀ d f menu point complete
  seededIssuedEvidence a Q input b₀ desks d (pinnedReads f) menu (sites a Q) S.back (trials a Q)

theorem seededSharedAtDraw
    (release :
      let S := seededSharedPopulation a Q input desks b₀ d f menu point complete
      letI := S.memberTab
      ChainReleaseLocal S.d (bank a Q) Q (sites a Q) S.back (trials a Q) S.readout) :
    let S := seededSharedPopulation a Q input desks b₀ d f menu point complete
    letI := S.memberTab
    AtDraw S.rows Q (sites a Q) S.back (trials a Q) := by
  let S := seededSharedPopulation a Q input desks b₀ d f menu point complete
  letI := S.memberTab
  letI : Nonempty (Fin S.dk.N) := S.neFin
  exact sharedAtDrawOfRelease input (seededPinnedData a Q input desks b₀ d menu) (pinnedReads f)
    (bank a Q) Q (seededPaidTag a Q input b₀) (seededPaidAccepted a Q input)
    (sites a Q) S.back (trials a Q) (tg a Q input (seededSelector a Q input)).rep_tags (messages a Q)
    (seededSharedPopulation_issued a Q input desks b₀ d f menu point complete) S.readout release

theorem seededSharedAtDraw_of_tape
    {policy : RawTable → Coins → History size → Query → Bool}
    (factor : ∀ t : SeededMember a Q input, d.release t =
      policy t.val.2.1.1 (coinAt (seededTags a Q input) a (domain a Q)
        (Tp (min 4 (Q - 2)) × Fin (decoded a Q input).N) t.val)) :
    let S := seededSharedPopulation a Q input desks b₀ d f menu point complete
    letI := S.memberTab
    AtDraw S.rows Q (sites a Q) S.back (trials a Q) := by
  let S := seededSharedPopulation a Q input desks b₀ d f menu point complete
  letI := S.memberTab
  apply seededSharedAtDraw a Q input desks b₀ d f menu point complete
  exact sharedRelease_of_tape input (seededPinnedData a Q input desks b₀ d menu) (pinnedReads f)
    (bank a Q) Q (seededPaidTag a Q input b₀) (seededPaidAccepted a Q input)
    (sites a Q) S.back (trials a Q) S.readout factor

#print axioms seededSharedAtDraw_of_tape
#print axioms seededSharedPopulation
#print axioms seededSharedPopulation_issued
#print axioms seededSharedAtDraw
end
end Uniform2752.Reader.ConcreteKernel.InstalledPosterior
