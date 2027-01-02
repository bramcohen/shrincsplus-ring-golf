import ReaderInstalledSeededCoordinates2752
import Uniform2752NonceVisibleGrid
import Uniform2752MaskFirstFacts

/-! See ReaderSeededGridFamily2752.md. -/
namespace Uniform2752.Reader.ConcreteKernel.InstalledPosterior
open ShrincsGolf
open _root_.Alias29.Digest (Answer)
open _root_.Alias29.U2752 (legacy2752 images2752)
open _root_.Uniform2752.Reader.ConcretePopulation.ConcretePopulationSpec (C F tg)
open _root_.Uniform2752.Reader.KernelMatch (matchedPerm2752)
open _root_.Uniform2752.Reader.PaidCylinder (paidBase_ft paidBase_fs paidBase_fb paidBase_fo)
open _root_.Uniform2752.Reader.SourceObservation (gridRow gridSuffix gridTag)
open _root_.Uniform2752.Reuse.Mask (avgKeys nu law_of_facts)
open _root_.Uniform2752.Reuse.Mask.LogRows (Ut₀ Us₀ Ub₀ Uo₀)
open Uniform2754.Compiler.Tape
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (Tp)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain bank)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Laws)
open Short2755.Primary.RootGame.Alias29.External (Game)
open Short2755.Primary.RootGame.Alias29.External.Experiment (original)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge (PairGrid active_exists gameAt)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log (slots)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open scoped Classical

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 220000

variable (a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes) (Q : ℕ) (input : Input legacy2752.sizes .sign)

theorem seeded_laws : Laws (avgKeys nu (original (domain a Q))) (F a Q input) :=
  law_of_facts
    (fun _ _ => Ut₀ (bank a Q) (C a Q input)) (fun _ _ => Us₀ (bank a Q) (C a Q input))
    (fun _ _ => Ub₀ (bank a Q) (C a Q input)) (fun _ _ => Uo₀ (bank a Q) (C a Q input))
    (fun _ _ => paidBase_ft (bank a Q) input) (fun _ _ => paidBase_fs (bank a Q) input)
    (fun _ _ => paidBase_fb (bank a Q) input) (fun _ _ => paidBase_fo (bank a Q) input)

theorem seeded_tag_nonempty : Nonempty (seededTags a Q input).B := by
  let t := tg a Q input (seededSelector a Q input)
  exact active_exists (F a Q input) t.T t.rep_tags t.hu t.full (seeded_laws a Q input)

variable {K V : Type}
    (P : Template K V (eligible (F a Q input) (seededTags a Q input) a (domain a Q)
      (Tp (min 4 (Q - 2)) × Fin (decoded a Q input).N)))

theorem seeded_index_nonempty : Nonempty (SeededMember a Q input × Tp (Q - 6)) := by
  letI : Nonempty (Fin (decoded a Q input).N) := ⟨⟨0,(decoded a Q input).hN⟩⟩
  letI : Nonempty P.spare := P.hasSpare
  let t := tg a Q input (seededSelector a Q input)
  have live : Nonempty (LiveCarrier (Q := Q) P) :=
    ready_nonempty (F a Q input) t.T a (domain a Q) P.aux (Q - 6) t.rep_tags (seeded_laws a Q input)
  obtain ⟨u⟩ := live
  let z := (P.link (Q - 6)).symm u
  exact ⟨(z.1,z.2.2.2)⟩

def seededGridTag :=
  tagRow_of_perm (F a Q input) (seededTags a Q input) a (domain a Q) (Fin (decoded a Q input).N)
    (rowFresh a Q input) (seededSame a Q input) (proposal a Q input)

def seededGridHead :=
  obsHead_of_perm (F a Q input) (seededTags a Q input) a (domain a Q) (Fin (decoded a Q input).N)
    (rowFresh a Q input) (seededSame a Q input) (obsHead a Q input)

abbrev SeededGrid :=
  TaggedPaidGrid (Q := Q) P (seededGridTag a Q input)

theorem movedRow_grid (u : LiveCarrier (Q := Q) P) :
    movedRow a Q input ((P.link (Q - 6)).symm u).1 =
      matchedPerm2752 (F a Q input) (seededTags a Q input) a (domain a Q)
        (Fin (decoded a Q input).N) (rowFresh a Q input) (seededSame a Q input)
        (gridRow (F := F a Q input) (seededTags a Q input) a (domain a Q) Q (Fin (decoded a Q input).N) P u.val) := by
  unfold movedRow freshAtMember
  rw [liftedPerm2752_row] <;> rfl

def gridPaidIndex (g : SeededGrid a Q input P) : SeededMember a Q input × Tp (Q - 6) :=
  (((P.link (Q - 6)).symm g.carrier).1,
   gridSuffix (F := F a Q input) (seededTags a Q input) a (domain a Q) Q (Fin (decoded a Q input).N) P g.carrier.val)

theorem grid_member_proposal (g : SeededGrid a Q input P) :
    proposal a Q input (movedRow a Q input (gridPaidIndex a Q input P g).1) = some g.tag := by
  change proposal a Q input (movedRow a Q input ((P.link (Q - 6)).symm g.carrier).1) = _
  rw [movedRow_grid a Q input P g.carrier]
  exact g.tagged

private def padIndex (i : SeededMember a Q input × Tp (Q - 6)) :
    SeededMember a Q input × Tables (domain a Q) × P.spare × Tp (Q - 6) :=
  (i.1,fun _ => 0,Classical.choice P.hasSpare,i.2)

def seededGridPoint (b₀ : (seededTags a Q input).B) (i : SeededMember a Q input × Tp (Q - 6)) :
    SeededGrid a Q input P where
  carrier := (P.link (Q - 6)) (padIndex a Q input P i)
  halves := (0,0)
  tag := seededLabel a Q input b₀ (movedRow a Q input i.1)
  tagged := by
    let u := (P.link (Q - 6)) (padIndex a Q input P i)
    change proposal a Q input (matchedPerm2752 (F a Q input) (seededTags a Q input) a (domain a Q)
      (Fin (decoded a Q input).N) (rowFresh a Q input) (seededSame a Q input)
      (gridRow (F := F a Q input) (seededTags a Q input) a (domain a Q) Q (Fin (decoded a Q input).N) P u.val)) = _
    rw [← movedRow_grid a Q input P u]
    change proposal a Q input (movedRow a Q input ((P.link (Q - 6)).symm
      ((P.link (Q - 6)) (padIndex a Q input P i))).1) = _
    rw [Equiv.symm_apply_apply]
    obtain ⟨b, picked⟩ := movedRow_proposal a Q input i.1
    change proposal a Q input (movedRow a Q input i.1) =
      some (seededLabel a Q input b₀ (movedRow a Q input i.1))
    simp only [seededLabel, picked, Option.getD_some]

theorem gridPaidIndex_point (b₀ : (seededTags a Q input).B) (i : SeededMember a Q input × Tp (Q - 6)) :
    gridPaidIndex a Q input P (seededGridPoint a Q input P b₀ i) = i := by
  let z := (P.link (Q - 6)).symm ((P.link (Q - 6)) (padIndex a Q input P i))
  change (z.1,z.2.2.2) = i
  dsimp only [z]
  rw [Equiv.symm_apply_apply] <;> rfl

variable (b₀ : (seededTags a Q input).B)
    (desks : (seededTags a Q input).B → ReaderService.Desk images2752.sizes)

def seededGameAt (b : (seededTags a Q input).B) : Game Answer :=
  let t := tg a Q input (seededSelector a Q input)
  gameAt (F a Q input) t.T Q (slots t.T a Q (seededPanels a Q input desks) b₀) t.hu b

theorem seededCopies_grid (g : SeededGrid a Q input P) :
    seededCopies a Q input b₀ desks (gridPaidIndex a Q input P g) =
      gridPaidCopy P (seededGridTag a Q input) (seededGridHead a Q input) (seededGameAt a Q input b₀ desks) g := by
  let e := movedRow a Q input (gridPaidIndex a Q input P g).1
  have picked := grid_member_proposal a Q input P g
  have head : obsHead a Q input e =
      seededGridHead a Q input
        (gridRow (F := F a Q input) (seededTags a Q input) a (domain a Q) Q (Fin (decoded a Q input).N) P g.carrier.val) :=
    congrArg (obsHead a Q input) (movedRow_grid a Q input P g.carrier)
  change PaidCopy.mk _ _ (seededLabel a Q input b₀ e) (obsHead a Q input e)
      (seededGame a Q input desks b₀ e) =
    PaidCopy.mk _ _ g.tag (seededGridHead a Q input _) (seededGameAt a Q input b₀ desks g.tag)
  rw [head]
  simp only [seededLabel, seededGame, seededGameAt, show proposal a Q input e = some g.tag from picked,
    Option.getD_some]

variable (d : DirectData (SeededMember a Q input)) (f : OwnerInputs (SeededMember a Q input))
    (menu : Menu Supplier.Var) (point : PointOwner) (complete : _root_.Alias29.U2752.SignerLog.sub.Completeness)

theorem seededPopulation_tagRow :
    (seededPopulation a Q input desks b₀ d f menu point complete).tagRow = seededGridTag a Q input := by
  funext e
  let y := matchedPerm2752 (F a Q input) (seededTags a Q input) a (domain a Q)
    (Fin (decoded a Q input).N) (rowFresh a Q input) (seededSame a Q input) e
  change (if rowFresh a Q input y then proposal a Q input y else none) = proposal a Q input y
  cases h : rowFresh a Q input y
  · simp [h, proposal_eq_none a Q input y h]
  · simp [h]

theorem seededPopulation_tagged_ready
    (i : PairGrid ((seededPopulation a Q input desks b₀ d f menu point complete).P.space (Q - 6)))
    (b : (seededTags a Q input).B) :
    let S := seededPopulation a Q input desks b₀ d f menu point complete
    gridTag (F := F a Q input) (seededTags a Q input) a (domain a Q) Q (Fin (decoded a Q input).N) S.P S.tagRow i = some b →
    ∃ g : SeededGrid a Q input S.P, g.carrier.val = i.1 ∧ g.halves = i.2 ∧ g.tag = b := by
  intro S tagged
  have live : S.B.usable i.1 := by
    by_contra idle
    rw [S.idle_of_unusable i idle] at tagged
    cases tagged
  have picked : gridTag (F := F a Q input) (seededTags a Q input) a (domain a Q) Q (Fin (decoded a Q input).N)
      S.P (seededGridTag a Q input) i = some b := by
    simpa only [seededPopulation_tagRow a Q input b₀ desks d f menu point complete] using tagged
  exact ⟨⟨⟨i.1,live⟩,i.2,b,picked⟩,rfl,rfl,rfl⟩

#print axioms seeded_laws
#print axioms seeded_tag_nonempty
#print axioms seeded_index_nonempty
#print axioms movedRow_grid
#print axioms grid_member_proposal
#print axioms gridPaidIndex_point
#print axioms seededCopies_grid
#print axioms seededPopulation_tagRow
#print axioms seededPopulation_tagged_ready
end
end Uniform2752.Reader.ConcreteKernel.InstalledPosterior
