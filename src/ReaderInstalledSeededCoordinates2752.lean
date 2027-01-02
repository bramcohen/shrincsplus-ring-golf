import ReaderSeededPopulation2752
import ReaderSeededTagSplice2752
import Uniform2752NonceMatchedCopies
import Uniform2752NonceAlignedPadding

/-! See ReaderInstalledSeededCoordinates2752.md. -/
namespace Uniform2752.Reader.ConcreteKernel.InstalledPosterior
open ShrincsGolf
open _root_.Alias29.Contest (extend)
open _root_.Alias29.U2752 (SignerLog legacy2752 images2752)
open _root_.Uniform2752.Reader.ConcretePopulation.ConcretePopulationSpec (F)
open _root_.Uniform2752.Reader.PM (quarter_book)
open _root_.Uniform2752.Reader.QuarterShift (phiShift phiShiftEquiv)
open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (usable)
open Short2755.Primary.RootGame.Alias29.External.Projection (FibTab msg)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Uniform2754.Compiler.Tape
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (Tp)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain bank messages)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
open DirectColumn (SeedWords)
open scoped Classical

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 220000

variable (a : Adversary SignerLog.sub.sizes) (Q : ℕ) (input : Input legacy2752.sizes .sign)

def seededLabel (b₀ : (seededTags a Q input).B) (e : SeededRows a Q input) :=
  (proposal a Q input e).getD b₀

def seededFiber (b₀ : (seededTags a Q input).B) (e : SeededRows a Q input) : FibTab :=
  (rowValue a Q input e).2.2.2.2.getD (tagData a Q input b₀).fiber

def replayRecord (b : (seededTags a Q input).B) : TagRecord (domain a Q) :=
  (seededRecord a Q input b).unshift (quarter_book (bank a Q)) (tagData a Q input b).seed

theorem replayRecord_leaf_eq
    (desks : (seededTags a Q input).B → ReaderService.Desk images2752.sizes)
    (b : (seededTags a Q input).B) :
    tagLeaf (replayRecord a Q input) desks b = tagLeaf (seededRecord a Q input) desks b :=
  tagLeaf_unshift (quarter_book (bank a Q)) (seededRecord a Q input)
    (fun b => (tagData a Q input b).seed) desks b

variable (b₀ : (seededTags a Q input).B)

theorem seeded_decode :
    LiveTagDecode (seededTags a Q input) a (domain a Q) (Fin (decoded a Q input).N)
      (rowFresh a Q input) (seededLabel a Q input b₀)
      (fun e => (rowValue a Q input e).2.2.2.1) (seededFiber a Q input b₀)
      (replayRecord a Q input) := by
  intro e on
  obtain ⟨fib, atFiber, _⟩ := row_live_fiber a Q input e on
  let b := rowTag a Q input e fib on atFiber
  have picked : proposal a Q input e = some b :=
    proposal_of_fiber a Q input e fib on atFiber
  obtain ⟨raw, _, table, coin, fiber, seed⟩ := (proposal_eq_some_iff a Q input e b).mp picked
  let key := tagData a Q input b
  let dummy := (rowValue a Q input e).2.2.2.1
  have project : phiShift (domain a Q) (quarter_book (bank a Q)) key.seed key.target =
      spliceMsg e.2.2.1 dummy := by
    rw [← table, ← seed]
    exact phiShift_spliced_inverse (quarter_book (bank a Q)) (rowValue a Q input e).1 e.2.2.1 dummy
  have selector : seededFiber a Q input b₀ e = key.fiber := by
    simp only [seededFiber, fiber, Option.getD_some]
  have tag : seededLabel a Q input b₀ e = b := by
    simp only [seededLabel, picked, Option.getD_some]
  change replayRecord a Q input (seededLabel a Q input b₀ e) =
    freshTag (seededTags a Q input) a (domain a Q) (Fin (decoded a Q input).N)
      (fun e => (rowValue a Q input e).2.2.2.1) (seededFiber a Q input b₀) e
  rw [tag]
  change TagRecord.mk key.raw (phiShift (domain a Q) (quarter_book (bank a Q)) key.seed key.target)
      ((coinSample a).out key.coin) key.fiber =
    TagRecord.mk e.2.1.1 (spliceMsg e.2.2.1 dummy)
      ((coinSample a).out e.2.2.2.1.1) (seededFiber a Q input b₀ e)
  rw [project, selector, ← raw, ← coin]

theorem seeded_frame_word (e : SeededRows a Q input) (b : (seededTags a Q input).B)
    (picked : proposal a Q input e = some b) (on : rowFresh a Q input e = true) (l : Salt × Message) :
    (seededRecord a Q input b).selector (l,(obsHead a Q input e).2 l) =
      observedWords a Q e.2.2.1 l := by
  have pos : 0 < kernel a Q input e.2.1.1 e.2.2.1 (rowValue a Q input e) :=
    (decoded a Q input).weight_pos e.2.1.1 e.2.2.1 e.2.2.2.2
  let live := fun s : SeedWords => decide (usable (rowDecisions a Q input e.2.2.1 s))
  let dec := fun s : SeedWords => targetDecoder a Q input e.2.1.1 (shift a Q s e.2.2.1)
  obtain ⟨fib, hfib, fixed⟩ := posteriorProductWt_frame live dec (observedWords a Q e.2.2.1)
    (rowValue a Q input e) on pos
  obtain ⟨_,_,_,_,indexed,_⟩ := (proposal_eq_some_iff a Q input e b).mp picked
  have eq : fib = (tagData a Q input b).fiber := Option.some.inj (hfib.symm.trans indexed)
  change (tagData a Q input b).fiber (l,dec (rowValue a Q input e).1 (observedWords a Q e.2.2.1 l)) = _
  rw [← eq]
  exact fixed l

variable (desks : (seededTags a Q input).B → ReaderService.Desk images2752.sizes)

def seededCopies (u : SeededMember a Q input × Tp (Q - 6)) :
    PaidCopy (SeededMember a Q input) (seededTags a Q input).B (Q - 6) :=
  matchedCopies (F a Q input) (seededTags a Q input) a (domain a Q) Q
    (Fin (decoded a Q input).N) (rowFresh a Q input) (seededSame a Q input)
    (obsHead a Q input) (seededGame a Q input desks b₀) (seededLabel a Q input b₀) u

theorem seededCopies_frames :
    letI := seededMemberTab a Q input
    FrameCoordinate Q (seededCopies a Q input b₀ desks) (fun b => (seededRecord a Q input b).selector) := by
  intro inst i l
  letI := seededMemberTab a Q input
  let e := movedRow a Q input i.1
  obtain ⟨b, picked⟩ := movedRow_proposal a Q input i.1
  change (seededRecord a Q input (seededLabel a Q input b₀ e)).selector (l,(obsHead a Q input e).2 l) =
    ordinaryHash i.1 (msg l.1 l.2)
  rw [seededLabel, picked, Option.getD_some,
    seeded_frame_word a Q input e b picked (movedRow_fresh a Q input i.1) l]
  rw [ordinaryHash, extend, dif_pos (messages a Q l.1 l.2)] <;> rfl

theorem seededCopies_alignment :
    letI := seededMemberTab a Q input
    MemberAlignment Q (seededCopies a Q input b₀ desks) (replayRecord a Q input) :=
  matched_alignment_live (F a Q input) (seededTags a Q input) a (domain a Q) Q
    (Fin (decoded a Q input).N) (rowFresh a Q input) (seededSame a Q input)
    (obsHead a Q input) (seededGame a Q input desks b₀) (seededLabel a Q input b₀)
    (fun e => (rowValue a Q input e).2.2.2.1) (seededFiber a Q input b₀)
    (replayRecord a Q input) (seeded_decode a Q input b₀)

theorem seededCopies_padding :
    letI := seededMemberTab a Q input
    PadCoordinate Q (seededCopies a Q input b₀ desks) := by
  intro inst
  letI := seededMemberTab a Q input
  exact padCoordinate_of_memberAlignment (seededCopies_alignment a Q input b₀ desks)

#print axioms replayRecord_leaf_eq
#print axioms seeded_decode
#print axioms seeded_frame_word
#print axioms seededCopies_frames
#print axioms seededCopies_alignment
#print axioms seededCopies_padding
end
end Uniform2752.Reader.ConcreteKernel.InstalledPosterior
