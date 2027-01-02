import ReaderSeededOpening2752
import ReaderSeededSharedPopulation2752
import ReaderOrdinaryAllocation2752
import ReaderWriterLaunch2752

/-! Exact weight of the missed clauses on the full shared reader grid. -/
namespace Uniform2752.Reader.ConcreteKernel.InstalledPosterior

open ShrincsGolf Finset
open _root_.Alias29.U2752 (legacy2752 images2752)
open _root_.Alias29.U2754.Digest (Answer)
open _root_.Alias29.Contest (machinePrograms)
open _root_.Uniform2752.Reader.ConcretePopulation.ConcretePopulationSpec (F)
open _root_.Uniform2752.Reader.SourceObservation (gridTag gridObs gridRow gridSuffix)
open Short2755.Primary.RootGame.Alias29.External.Stopped (signal)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Uniform2754.Compiler.Tape
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (Tp)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain bank sites trials)
open ReaderService.MarkCapacity
open scoped Classical

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 25000
set_option synthInstance.maxHeartbeats 220000

variable (a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes) (Q : ℕ) (input : Input legacy2752.sizes .sign)
    (b₀ : (seededTags a Q input).B)
    (desks : (seededTags a Q input).B → ReaderService.Desk images2752.sizes)
    (d : DirectData (SeededMember a Q input)) (f : OwnerInputs (SeededMember a Q input))
    (menu : Menu Supplier.Var) (point : PointOwner) (complete : _root_.Alias29.U2752.SignerLog.sub.Completeness)

local notation "S" => seededSharedPopulation a Q input desks b₀ d f menu point complete
local notation "T" => seededTags a Q input
local notation "R" => Fin (decoded a Q input).N
local notation "D" => domain a Q
local notation "I" => SeededMember a Q input × Tp (Q - 6)
local notation "BaseGrid" => PairGrid (S.P.space (Q - 6))
local notation "LiveGrid" => {z : BaseGrid // S.B.usable z.1}
local notation "family" => seededCopies a Q input b₀ desks
local notation "pg" => machinePrograms images2752

def sharedGridCopy (z : LiveGrid) : I :=
  letI := S.memberTab
  (indexAt S.rows Q (sites a Q) S.back ⟨z.val.1,z.property⟩,
    gridSuffix (F := F a Q input) T a D Q R S.P z.val.1)

local notation "idx" => sharedGridCopy a Q input b₀ desks d f menu point complete

theorem sharedGridCopy_tag (z : LiveGrid) :
    gridTag (F := F a Q input) T a D Q R S.P S.tagRow z.val = some (family (idx z)).tag := by
  have tag := seededShared_gridTag a Q input desks b₀ d f menu point complete z.val z.property
  exact tag

theorem sharedGridCopy_atom (z : LiveGrid) :
    paidAtom Q family (seededPaidPrefix a Q input) (idx z) = gridObs (F := F a Q input) T a D Q R S.P S.obsHead z.val := by
  let i := idx z
  have head : (family i).head = S.obsHead (gridRow (F := F a Q input) T a D Q R S.P z.val.1) :=
    congrArg (obsHead a Q input)
      (movedRow_grid a Q input S.P (⟨z.val.1,z.property⟩ : LiveCarrier (Q := Q) S.P))
  unfold paidAtom gridObs
  change ((family i).head.1, (family i).head.2,
      _root_.Uniform2752.Reader.SourceObservation.joinTape Q (seededPaidPrefix a Q input i) (family i).suffix) =
    ((S.obsHead (gridRow (F := F a Q input) T a D Q R S.P z.val.1)).1,
      (S.obsHead (gridRow (F := F a Q input) T a D Q R S.P z.val.1)).2, _)
  rw [head] <;> rfl

def copyCovered
    (row : T.B × ReaderLeaf.DeskKey → Fin 14)
    (targets : T.B × ReaderLeaf.DeskKey → Answer → Prop)
    (i : I) : Prop :=
  let x := family i
  let leaf := tagLeaf (seededRecord a Q input) desks x.tag
  let u := paidAtom Q family (seededPaidPrefix a Q input) i
  signal x.game ((leaf.paidTag pg a (Q - 2)).terminalCore x.game u) ∨
    ∃ k w, leaf.eligibleAnswer pg a (Q - 2) x.game u (fun k => row (x.tag,k)) k w ∧
      targets (x.tag,k) w

theorem copyCovered_iff
    (row : T.B × ReaderLeaf.DeskKey → Fin 14)
    (targets : T.B × ReaderLeaf.DeskKey → Answer → Prop)
    (fit : Admissible row targets) (i : I) :
    let x := family i
    let leaf := tagLeaf (seededRecord a Q input) desks x.tag
    let u := paidAtom Q family (seededPaidPrefix a Q input) i
    copyCovered a Q input b₀ desks row targets i ↔
      ((leaf.assign (fun k => row (x.tag,k)) (fun k => targets (x.tag,k))).paidTag
        pg a (Q - 2)).marked x.game u := by
  intro x leaf u
  exact (leaf.mark_iff pg a (Q - 2) x.game u
    (fun k => row (x.tag,k)) (fun k => targets (x.tag,k)) (fun k => fit (x.tag,k))).symm

def gridCovered
    (row : T.B × ReaderLeaf.DeskKey → Fin 14)
    (targets : T.B × ReaderLeaf.DeskKey → Answer → Prop)
    (z : BaseGrid) : Prop :=
  ∃ live : S.B.usable z.1, copyCovered a Q input b₀ desks row targets (idx ⟨z,live⟩)

theorem gridCovered_iff_marked
    (row : T.B × ReaderLeaf.DeskKey → Fin 14)
    (targets : T.B × ReaderLeaf.DeskKey → Answer → Prop)
    (fit : Admissible row targets) (z : LiveGrid) :
    let b := (family (idx z)).tag
    let leaf := tagLeaf (seededRecord a Q input) desks b
    let u := gridObs (F := F a Q input) T a D Q R S.P S.obsHead z.val
    gridCovered a Q input b₀ desks d f menu point complete row targets z.val ↔
      ((leaf.assign (fun k => row (b,k)) (fun k => targets (b,k))).paidTag
        pg a (Q - 2)).marked (seededGameAt a Q input b₀ desks b) u := by
  intro b leaf u
  have atom : paidAtom Q family (seededPaidPrefix a Q input) (idx z) = u :=
    sharedGridCopy_atom a Q input b₀ desks d f menu point complete z
  have game : (family (idx z)).game = seededGameAt a Q input b₀ desks b :=
    seededGame_of_proposal a Q input desks b₀ (movedRow a Q input (idx z).1)
      (seededPaidTag a Q input b₀ (idx z).1) (seededPaidTag_selected a Q input b₀ (idx z).1)
  rw [← atom, ← game]
  refine Iff.trans ?_ (copyCovered_iff a Q input b₀ desks row targets fit (idx z))
  constructor
  · rintro ⟨live,hit⟩
    exact hit
  · intro hit
    exact ⟨z.property,hit⟩

def launchCandidate (z : LiveGrid) : Prop :=
  letI := S.memberTab
  let w := runTrial S.rows Q (sites a Q) S.back (trials a Q) z.val
  w.Clear ∧ (∀ i ≤ Q - 6, w.Agree i) ∧ ¬ w.I

local notation "candidate" => launchCandidate a Q input b₀ desks d f menu point complete

def launchWeight (i : I) : ℚ :=
  ((univ.filter fun z : LiveGrid => candidate z ∧ idx z = i).card : ℚ)

theorem weighted_grid_misses
    (row : T.B × ReaderLeaf.DeskKey → Fin 14)
    (targets : T.B × ReaderLeaf.DeskKey → Answer → Prop) :
    let covered := copyCovered a Q input b₀ desks row targets
    (((univ.filter fun z : LiveGrid => candidate z ∧ ¬ covered (idx z)).card : ℚ)) =
      ∑ i : I, if covered i then 0 else launchWeight a Q input b₀ desks d f menu point complete i := by
  intro covered
  let s := univ.filter candidate
  have filtered : (univ.filter fun z : LiveGrid => candidate z ∧ ¬ covered (idx z)) =
      s.filter (fun z => ¬ covered (idx z)) := by
    ext z
    simp [s]
  rw [filtered]
  calc
    _ = ∑ z ∈ s, if covered (idx z) then (0 : ℚ) else 1 := by
      simp only [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, mul_one]
    _ = ∑ i : I, ∑ z ∈ s.filter (fun z => idx z = i), if covered (idx z) then (0 : ℚ) else 1 :=
      (sum_fiberwise (s := s) (g := idx) (f := fun z => if covered (idx z) then (0 : ℚ) else 1)).symm
    _ = _ := by
      apply sum_congr rfl
      intro i _
      rw [sum_congr rfl (fun z mem => by rw [(mem_filter.mp mem).2])]
      have fibre : s.filter (fun z => idx z = i) =
          univ.filter (fun z : LiveGrid => candidate z ∧ idx z = i) := by
        ext z
        simp [s]
      rw [fibre]
      by_cases hit : covered i <;> simp [hit,launchWeight,nsmul_eq_mul]

theorem weighted_full_grid_misses
    (row : T.B × ReaderLeaf.DeskKey → Fin 14)
    (targets : T.B × ReaderLeaf.DeskKey → Answer → Prop) :
    let covered := copyCovered a Q input b₀ desks row targets
    let marked := gridCovered a Q input b₀ desks d f menu point complete row targets
    (((univ.filter fun z : BaseGrid =>
      (∃ live : S.B.usable z.1, candidate ⟨z,live⟩) ∧ ¬ marked z).card : ℚ)) =
      ∑ i : I, if covered i then 0 else launchWeight a Q input b₀ desks d f menu point complete i := by
  intro covered marked
  let coe : LiveGrid ↪ BaseGrid := ⟨Subtype.val, Subtype.val_injective⟩
  let s := univ.filter (fun z : LiveGrid => candidate z ∧ ¬ covered (idx z))
  have full : s.map coe = univ.filter
      (fun z : BaseGrid => (∃ live : S.B.usable z.1, candidate ⟨z,live⟩) ∧ ¬ marked z) := by
    ext z
    constructor
    · intro hz
      obtain ⟨v,inS,eq⟩ := mem_map.mp hz
      change v.val = z at eq
      subst z
      obtain ⟨yes,no⟩ := (mem_filter.mp inS).2
      refine mem_filter.mpr ⟨mem_univ _,⟨⟨v.property,yes⟩,?_⟩⟩
      rintro ⟨live,hit⟩
      exact no hit
    · intro hz
      obtain ⟨⟨live,yes⟩,no⟩ := (mem_filter.mp hz).2
      apply mem_map.mpr
      refine ⟨⟨z,live⟩,mem_filter.mpr ⟨mem_univ _,yes,?_⟩,rfl⟩
      exact fun hit => no ⟨live,hit⟩
  rw [← full, card_map]
  exact weighted_grid_misses a Q input b₀ desks d f menu point complete row targets

#print axioms gridCovered_iff_marked
#print axioms weighted_full_grid_misses
#print axioms sharedGridCopy_tag
#print axioms sharedGridCopy_atom
#print axioms copyCovered_iff
#print axioms weighted_grid_misses
end
end Uniform2752.Reader.ConcreteKernel.InstalledPosterior
