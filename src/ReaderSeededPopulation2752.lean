import ReaderInstalledSeedPanels2752
import Uniform2752NonceInstalledWinner
import Uniform2752NoncePosteriorMatched

/-! Seed-refined count and Room on the same installed member data. -/
namespace Uniform2752.Reader.ConcreteKernel.InstalledPosterior
open Finset ShrincsGolf Uniform2754.Compiler
open _root_.Alias29.Digest (Answer)
open _root_.Alias29.Contest (extend)
open _root_.Alias29.U2752 (legacy2752 images2752)
open _root_.Uniform2752.Reader.ConcretePopulation.ConcretePopulationSpec
  (F tg installedFresh_same InstalledRows installedPopulation installedPinnedRoom)
open _root_.Uniform2752.Reader.ConcreteKernel (liftedPerm2752_raw)
open _root_.Uniform2752.Reader.KernelMatch (matchedPerm2752 matchedPerm2752_fresh_live)
open _root_.Uniform2752.Reader.SourceObservation (stripPrefix gridRow gridTag)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (Tp)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain bank messages)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.Alias29.External (Game)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge (PairGrid gameAt)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log (slots)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 220000
attribute [local irreducible] _root_.Alias29.U2754.Images.Bank.book

variable (a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes) (Q : ℕ) (input : Input legacy2752.sizes .sign)

abbrev SeededMember :=
  Member (F a Q input) (seededTags a Q input) a (domain a Q)
    (Tp (min 4 (Q - 2)) × Fin (decoded a Q input).N)

abbrev seededSame := installedFresh_same (input := input) (sel := seededSelector a Q input)

def seededMemberTab : MemberTab (SeededMember a Q input) (domain a Q) :=
  liftedMemberTab2752 (F a Q input) (seededTags a Q input) a (domain a Q) Q
    (Fin (decoded a Q input).N) (rowFresh a Q input) (seededSame a Q input)

def movedRow (u : SeededMember a Q input) : SeededRows a Q input :=
  freshAtMember (F a Q input) (seededTags a Q input) a (domain a Q) Q
    (Fin (decoded a Q input).N) (rowFresh a Q input) (seededSame a Q input) u

theorem movedRow_raw (u : SeededMember a Q input) :
    (movedRow a Q input u).2.1.1 = u.val.2.1.1 := by
  unfold movedRow freshAtMember
  exact liftedPerm2752_raw (F a Q input) (seededTags a Q input) a (domain a Q) Q
    (Fin (decoded a Q input).N) (rowFresh a Q input) (seededSame a Q input) u.val

theorem movedRow_selected_coordinates (u : SeededMember a Q input)
    (b : (seededTags a Q input).B)
    (selected : proposal a Q input (movedRow a Q input u) = some b) :
    letI := seededMemberTab a Q input
    let key := tagData a Q input b
    key.raw = u.val.2.1.1 ∧ key.seed = (rowValue a Q input (movedRow a Q input u)).1 ∧
      key.target = spliceMsg (normalizedShift a Q key.raw key.seed (MemberTab.tab u))
        (rowValue a Q input (movedRow a Q input u)).2.2.2.1 := by
  let e := movedRow a Q input u
  let key := tagData a Q input b
  obtain ⟨raw, _, table, _, _, seed⟩ := (proposal_eq_some_iff a Q input e b).mp selected
  refine ⟨raw.symm.trans (movedRow_raw a Q input u), seed.symm, ?_⟩
  change key.target = spliceMsg (normalizedShift a Q key.raw key.seed e.2.2.1)
    (rowValue a Q input e).2.2.2.1
  rw [← table, rowSpliced, rowShifted, raw, seed]

theorem movedRow_fresh (u : SeededMember a Q input) :
    rowFresh a Q input (movedRow a Q input u) = true := by
  let T := seededTags a Q input
  let R := Fin (decoded a Q input).N
  let k : Member (F a Q input) T a (domain a Q) R :=
    ⟨(stripPrefix T a (domain a Q) Q R u.val).1, u.property⟩
  rw [movedRow, freshAtMember, liftedPerm2752_row]
  exact matchedPerm2752_fresh_live (F a Q input) T a (domain a Q) R
    (rowFresh a Q input) (seededSame a Q input) k

theorem movedRow_proposal (u : SeededMember a Q input) :
    ∃ b, proposal a Q input (movedRow a Q input u) = some b := by
  have fresh := movedRow_fresh a Q input u
  obtain ⟨fib, atFiber, _⟩ := row_live_fiber a Q input (movedRow a Q input u) fresh
  exact ⟨_, proposal_of_fiber a Q input (movedRow a Q input u) fib fresh atFiber⟩

theorem movedRow_frame (u : SeededMember a Q input) (b : (seededTags a Q input).B)
    (selected : proposal a Q input (movedRow a Q input u) = some b) (rm : Salt × Message) :
    letI := seededMemberTab a Q input
    (seededRecord a Q input b).selector (rm, (obsHead a Q input (movedRow a Q input u)).2 rm) =
      ordinaryHash u (msg rm.1 rm.2) := by
  let e := movedRow a Q input u
  change (tagData a Q input b).fiber (rm, (obsHead a Q input e).2 rm) =
    extend (domain a Q) ∅ e.2.2.1 (msg rm.1 rm.2)
  simpa only [observedWords, extend, dif_pos (messages a Q rm.1 rm.2)] using
    tagData_observed_word a Q input e b selected rm

theorem movedLabel_eq (u : SeededMember a Q input) :
    DirectColumn.movedLabel (seededTags a Q input) a Q (decoded a Q input)
      (fun t => t.2.1.1) (F a Q input) (rowFresh a Q input) (seededSame a Q input) u =
      ((rowValue a Q input (movedRow a Q input u)).1,
        (rowValue a Q input (movedRow a Q input u)).2.1) := rfl

variable (desks : (seededTags a Q input).B → Uniform2754.Compiler.Tape.ReaderService.Desk images2752.sizes)
  (b₀ : (seededTags a Q input).B)

def seededGame (e : SeededRows a Q input) : Game Answer :=
  let tg := tg a Q input (seededSelector a Q input)
  let z := slots tg.T a Q (seededPanels a Q input desks) b₀
  gameAt (F a Q input) tg.T Q z tg.hu ((proposal a Q input e).getD b₀)

theorem seededGame_of_proposal (e : SeededRows a Q input) (b : (seededTags a Q input).B)
    (selected : proposal a Q input e = some b) :
    let tg := tg a Q input (seededSelector a Q input)
    let z := slots tg.T a Q (seededPanels a Q input desks) b₀
    seededGame a Q input desks b₀ e = gameAt (F a Q input) tg.T Q z tg.hu b := by
  simp [seededGame, selected]

variable (d : DirectData (SeededMember a Q input)) (f : OwnerInputs (SeededMember a Q input))
  (menu : Menu Supplier.Var)

def seededPosteriorData : DirectData (SeededMember a Q input) :=
  letI := seededMemberTab a Q input
  posteriorData d (movedRow a Q input) (obsHead a Q input) (fun e => (rowValue a Q input e).2.1)
    (seededGame a Q input desks b₀)

def seededPinnedData : DirectData (SeededMember a Q input) :=
  DirectColumn.pinData (seededTags a Q input) a Q (decoded a Q input)
    (fun t => t.2.1.1) (F a Q input) (rowFresh a Q input) (seededSame a Q input)
    menu (seededPosteriorData a Q input desks b₀ d)

def seededOrderedData : DirectData (SeededMember a Q input) :=
  letI := seededMemberTab a Q input
  pinnedBase input (seededPinnedData a Q input desks b₀ d menu) f

theorem seeded_ordered_fields (u : SeededMember a Q input) :
    let r := (seededOrderedData a Q input desks b₀ d f menu).row u
    let e := movedRow a Q input u
    r.seed = (rowValue a Q input e).1 ∧
      r.signing.salt = (rowValue a Q input e).2.1 ∧
      starts r.signing.salt = (obsHead a Q input e).1 ∧
      r.signing.game = seededGame a Q input desks b₀ e :=
  ⟨rfl, rfl, rfl, rfl⟩

variable (point : PointOwner)

def seededInstalledRows (complete : _root_.Alias29.U2752.SignerLog.sub.Completeness) :
    InstalledRows a Q input (seededSelector a Q input) (seededPanels a Q input desks) where
  d := seededOrderedData a Q input desks b₀ d f menu
  orderedRoom := (installedPinnedRoom (a := a) (Q := Q) (input := input)
    (sel := seededSelector a Q input) point menu (seededPosteriorData a Q input desks b₀ d)
    (pinnedReads f)).1
  proposal := proposal a Q input
  obsHead_fresh := obsHead a Q input
  activeCount := fun b => seeded_panels_count a Q input desks b b
  complete := complete

def seededPopulation (complete : _root_.Alias29.U2752.SignerLog.sub.Completeness) :=
  installedPopulation (seededInstalledRows a Q input desks b₀ d f menu point complete)

theorem seeded_population_ordered (complete : _root_.Alias29.U2752.SignerLog.sub.Completeness) :
    let S := seededPopulation a Q input desks b₀ d f menu point complete
    letI := S.memberTab
    pinnedBase input S.d f = S.d :=
  (installedPinnedRoom (a := a) (Q := Q) (input := input)
    (sel := seededSelector a Q input) point menu (seededPosteriorData a Q input desks b₀ d)
    (pinnedReads f)).2

theorem seeded_winner_fields (complete : _root_.Alias29.U2752.SignerLog.sub.Completeness) (u : SeededMember a Q input) :
    let S := seededPopulation a Q input desks b₀ d f menu point complete
    let ordered := seeded_population_ordered a Q input desks b₀ d f menu point complete
    let V := S.winnerSpec (pinnedReads f) ordered
    let r := V.rows u
    let e := movedRow a Q input u
    r.seed = (rowValue a Q input e).1 ∧
      r.signing.salt = (rowValue a Q input e).2.1 ∧
      starts r.signing.salt = (obsHead a Q input e).1 ∧
      r.signing.game = seededGame a Q input desks b₀ e :=
  seeded_ordered_fields a Q input desks b₀ d f menu u

/-- A usable carrier supplies a proposal on the seed-refined winner population. -/
theorem seeded_winner_usable_tag (complete : _root_.Alias29.U2752.SignerLog.sub.Completeness) :
    let S := seededPopulation a Q input desks b₀ d f menu point complete
    let ordered := seeded_population_ordered a Q input desks b₀ d f menu point complete
    let V := S.winnerSpec (pinnedReads f) ordered
    ∀ i : PairGrid (V.P.space (Q - 6)),
      letI : Nonempty (Fin V.dk.N) := V.neFin
      gridTag (F := F a Q input) (seededTags a Q input) a (domain a Q) Q (Fin V.dk.N) V.P V.tagRow i = none →
        ¬ V.B.usable i.1 := by
  intro S ordered V i _ absent usable
  let T := seededTags a Q input
  let R := Fin (decoded a Q input).N
  let u : SeededMember a Q input := ⟨(V.P.flatten (Q - 6) i.1).1.1, usable⟩
  let y := matchedPerm2752 (F a Q input) T a (domain a Q) R
    (rowFresh a Q input) (seededSame a Q input) (gridRow (F := F a Q input) T a (domain a Q) Q R V.P i.1)
  have moved : movedRow a Q input u = y := by
    unfold movedRow freshAtMember y
    rw [liftedPerm2752_row] <;> rfl
  have fresh := movedRow_fresh a Q input u
  obtain ⟨b, tagged⟩ := movedRow_proposal a Q input u
  change (if rowFresh a Q input y then proposal a Q input y else none) = none at absent
  rw [← moved] at absent
  simp [fresh, tagged] at absent

#print axioms movedRow_raw
#print axioms movedRow_selected_coordinates
#print axioms movedRow_fresh
#print axioms movedRow_proposal
#print axioms movedRow_frame
#print axioms movedLabel_eq
#print axioms seededGame_of_proposal
#print axioms seeded_ordered_fields
#print axioms seededInstalledRows
#print axioms seededPopulation
#print axioms seeded_population_ordered
#print axioms seeded_winner_fields
#print axioms seeded_winner_usable_tag
end
end Uniform2752.Reader.ConcreteKernel.InstalledPosterior
