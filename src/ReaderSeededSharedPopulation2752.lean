import ReaderSeededReceiptComparison2752
import ReaderSharedAtDraw2752

/-! Use the shared catalog with the population's own fallback and readout. -/
namespace Uniform2752.Reader.ConcreteKernel.InstalledPosterior
open ShrincsGolf Uniform2754.Compiler
open _root_.Alias29.U2752 (legacy2752 images2752)
open _root_.Alias29.U2754.Images (RawTable)
open _root_.Uniform2752.Reader.ConcretePopulation.ConcretePopulationSpec (F tg)
open _root_.Uniform2752.Reader.ConcreteKernel (freshAtMember liftedPerm2752_row)
open _root_.Uniform2752.Reader.KernelMatch (matchedPerm2752)
open _root_.Uniform2752.Reader.SourceObservation (gridRow gridTag)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed (Menu starts)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.Supplier (Var)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (bank domain messages sites trials)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
  (AtDraw ChainReleaseLocal DirectData IssuedEvidence OwnerInputs PointOwner indexAt pinnedReads sharedAtDrawOfRelease
   sharedData sharedRelease_of_tape)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge (PairGrid gameAt)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log (slots)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (Tp)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.CappedWriter (size)
open Channel Channel.Live
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 27000
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000

variable (a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes) (Q : ℕ) (input : Input legacy2752.sizes .sign)
    (desks : (seededTags a Q input).B → Uniform2754.Compiler.Tape.ReaderService.Desk images2752.sizes)
    (b₀ : (seededTags a Q input).B)
    (d : DirectData (SeededMember a Q input)) (f : OwnerInputs (SeededMember a Q input))
    (menu : Menu Var) (point : PointOwner) (complete : _root_.Alias29.U2752.SignerLog.sub.Completeness)

def seededSharedPopulation :=
  letI := seededMemberTab a Q input
  { seededPopulation a Q input desks b₀ d f menu point complete with
    d := sharedData input (seededPinnedData a Q input desks b₀ d menu) (pinnedReads f)
      (bank a Q) Q (seededPaidTag a Q input b₀) (seededPaidAccepted a Q input)
    orderedRoom := seededSharedRoom a Q input b₀ desks d f menu point }

theorem seededShared_row_fields (t : SeededMember a Q input) :
    let S := seededSharedPopulation a Q input desks b₀ d f menu point complete
    let r := S.rows t
    let e := movedRow a Q input t
    r.seed = (rowValue a Q input e).1 ∧
      r.signing.salt = (rowValue a Q input e).2.1 ∧
      starts r.signing.salt = (obsHead a Q input e).1 ∧
      r.signing.game = seededGame a Q input desks b₀ e :=
  seeded_ordered_fields a Q input desks b₀ d f menu t

theorem seededShared_game_at_tag (t : SeededMember a Q input) :
    let S := seededSharedPopulation a Q input desks b₀ d f menu point complete
    let tg := tg a Q input (seededSelector a Q input)
    let z := slots tg.T a Q (seededPanels a Q input desks) b₀
    (S.rows t).signing.game = gameAt (F a Q input) tg.T Q z tg.hu (seededPaidTag a Q input b₀ t) := by
  exact (seededShared_row_fields a Q input desks b₀ d f menu point complete t).2.2.2.trans
    (seededGame_of_proposal a Q input desks b₀ (movedRow a Q input t)
      (seededPaidTag a Q input b₀ t) (seededPaidTag_selected a Q input b₀ t))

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

theorem seededShared_gridTag :
    let S := seededSharedPopulation a Q input desks b₀ d f menu point complete
    letI := S.memberTab
    letI : Nonempty (Fin S.dk.N) := S.neFin
    ∀ (i : PairGrid (S.P.space (Q - 6))) (live : S.B.usable i.1),
      gridTag (F := F a Q input) (seededTags a Q input) a (domain a Q) Q (Fin S.dk.N) S.P S.tagRow i =
        some (seededPaidTag a Q input b₀ (indexAt S.rows Q (sites a Q) S.back ⟨i.1, live⟩)) := by
  intro S _ _ i live
  let T := seededTags a Q input
  let R := Fin (decoded a Q input).N
  let t := indexAt S.rows Q (sites a Q) S.back ⟨i.1, live⟩
  let e := matchedPerm2752 (F a Q input) T a (domain a Q) R
    (rowFresh a Q input) (seededSame a Q input) (gridRow (F := F a Q input) T a (domain a Q) Q R S.P i.1)
  have moved : movedRow a Q input t = e := by
    unfold movedRow freshAtMember e
    rw [liftedPerm2752_row] <;> rfl
  change (if rowFresh a Q input e then proposal a Q input e else none) =
    some (seededPaidTag a Q input b₀ t)
  rw [← moved, if_pos (movedRow_fresh a Q input t)]
  exact seededPaidTag_selected a Q input b₀ t

#print axioms seededShared_gridTag
#print axioms seededSharedAtDraw_of_tape
#print axioms seededSharedPopulation
#print axioms seededShared_row_fields
#print axioms seededShared_game_at_tag
#print axioms seededSharedPopulation_issued
#print axioms seededSharedAtDraw
end
end Uniform2752.Reader.ConcreteKernel.InstalledPosterior
