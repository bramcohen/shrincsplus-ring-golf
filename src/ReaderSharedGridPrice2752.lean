import ReaderWeightedGridClauses2752
import ReaderRow7JointTest2752

/-! The common row-seven bid on the exact shared installed grid. -/
namespace Uniform2752.Reader.ConcreteKernel.InstalledPosterior

open ShrincsGolf Finset
open Short2755.Windows (floorQ)
open _root_.Alias29.U2752 (legacy2752 images2752)
open _root_.Alias29.U2754.Digest (Answer)
open _root_.Alias29.Contest (machinePrograms)
open _root_.Uniform2752.Reader.ConcretePopulation.ConcretePopulationSpec (F)
open _root_.Uniform2752.Reader.SourceObservation (gridTag gridObs)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Uniform2754.Compiler.Tape
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (Tp)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (bank domain sites)
open ReaderService ReaderService.MarkCapacity
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.CappedWriter (programs)
open scoped Classical

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 26000
set_option synthInstance.maxHeartbeats 240000

variable (a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes) (Q : ℕ) (input : Input legacy2752.sizes .sign)
    (b₀ : (seededTags a Q input).B)
    (desks : (seededTags a Q input).B → Desk images2752.sizes)
    (d : DirectData (SeededMember a Q input)) (f : OwnerInputs (SeededMember a Q input))
    (menu : Menu Supplier.Var) (point : PointOwner) (complete : _root_.Alias29.U2752.SignerLog.sub.Completeness)

local notation "S" => seededSharedPopulation a Q input desks b₀ d f menu point complete
local notation "T" => seededTags a Q input
local notation "R" => Fin (decoded a Q input).N
local notation "D" => domain a Q
local notation "LiveGrid" => {z : PairGrid (S.P.space (Q - 6)) // S.B.usable z.1}
local notation "family" => seededCopies a Q input b₀ desks
local notation "idx" => sharedGridCopy a Q input b₀ desks d f menu point complete
local notation "leafs" => tagLeaf (seededRecord a Q input) desks
local notation "pg" => machinePrograms images2752
local notation "obs" => fun z : LiveGrid => gridObs (F := F a Q input) T a D Q R S.P S.obsHead z.val

def sharedInstalledFee (z : LiveGrid) : ℚ :=
  letI := S.memberTab
  let GD := WalkGates.installedGridData S.rows Q (sites a Q) S.back
  LiveFees.installedFee S.B GD z.val.1 z.val.2.1 z.val.2.2

theorem shared_grid_fee_le_row7 (hQ : 6 ≤ Q)
    (matched :
      letI := S.memberTab
      ∀ i, (paidCopy S.d (bank a Q) Q (family i)).Matches (leafs (family i).tag).desk)
    (z : LiveGrid) :
    sharedInstalledFee a Q input b₀ desks d f menu point complete z ≤
      ((row7FeeSet (leafs (family (idx z)).tag).physical a (family (idx z)).game (obs z)).card : ℚ) * floorQ := by
  letI := S.memberTab
  have tagRow : S.tagRow = seededGridTag a Q input :=
    seededPopulation_tagRow a Q input b₀ desks d f menu point complete
  have selected : gridTag (F := F a Q input) T a D Q R S.P (seededGridTag a Q input) z.val =
      some (family (idx z)).tag := by
    rw [← tagRow]
    exact sharedGridCopy_tag a Q input b₀ desks d f menu point complete z
  let g : SeededGrid a Q input S.P := ⟨⟨z.val.1,z.property⟩,z.val.2,(family (idx z)).tag,selected⟩
  have same : family (idx z) = gridPaidCopy S.P (seededGridTag a Q input)
      (seededGridHead a Q input) (seededGameAt a Q input b₀ desks) g :=
    seededCopies_grid a Q input S.P b₀ desks g
  let l := leafs (family (idx z)).tag
  have tree : (paidCopy S.d (bank a Q) Q (family (idx z))).tree =
      l.physical.tree programs a (Q - 2) :=
    tag_tree S.d (bank a Q) Q family (seededRecord a Q input) desks
      (seededCopies_originalAlignment a Q input b₀ desks) (idx z)
  have test := installed_grid_fee_le_row7 S.d (bank a Q) (sites a Q) hQ
    (seededGridTag a Q input) (seededGridHead a Q input) (seededGameAt a Q input b₀ desks)
    g S.back l
  have paid := test (by rw [← same]; exact tree) (by rw [← same]; exact matched (idx z))
  rw [← same] at paid
  exact paid

def sharedLeafProjection : TagLeafProjection T.B where
  carry b := (leafs b).carry
  coins b := (leafs b).coins
  pk b := (leafs b).pk
  desk b := (leafs b).desk

theorem shared_grid_row7Test (hQ : 6 ≤ Q)
    (matched :
      letI := S.memberTab
      ∀ i, (paidCopy S.d (bank a Q) Q (family i)).Matches (leafs (family i).tag).desk)
    (targets : T.B → List (Entry images2752.sizes) → Query → Finset Answer)
    (capacity : ∀ b E q, ((targets b E q).card : ℚ) ≤ 2^256 * physicalCap 7) :
    ReaderLeaf.rowTest pg a (Q - 2) leafs
      (fun z : LiveGrid => (family (idx z)).tag) (fun z => (family (idx z)).game) obs
      (fun z : LiveGrid => gridCovered a Q input b₀ desks d f menu point complete (fun _ => 7)
        (fun k w => w ∈ targets k.1 k.2.1 k.2.2) z.val)
      (fun _ => 7) (sharedInstalledFee a Q input b₀ desks d f menu point complete) := by
  let P := sharedLeafProjection a Q input desks
  apply row7_joint_test P a (by omega) _ _ _ _ _ targets capacity
    (shared_grid_fee_le_row7 a Q input b₀ desks d f menu point complete hQ matched)
  intro z need
  let x := family (idx z)
  let l := leafs x.tag
  let u := paidAtom Q family (seededPaidPrefix a Q input) (idx z)
  have atom : u = obs z := sharedGridCopy_atom a Q input b₀ desks d f menu point complete z
  rw [← atom]
  obtain ⟨live,covered⟩ := need
  change copyCovered a Q input b₀ desks (fun _ => 7)
    (fun k w => w ∈ targets k.1 k.2.1 k.2.2) (idx z) at covered
  rcases covered with term | ⟨k,w,⟨j,avail,word⟩,hit⟩
  · exact .inl term
  · have atKey := avail.1
    rw [stream_at_suffix a l x.game u] at atKey
    have both := (right_route_iff (l.physical.walkViews pg a x.game u j) k).mp atKey
    refine .inr ⟨j,mem_filter.mpr ⟨mem_univ _,both.1⟩,?_⟩
    dsimp only
    rw [both.2,word]
    exact hit

#print axioms shared_grid_fee_le_row7
#print axioms shared_grid_row7Test
end
end Uniform2752.Reader.ConcreteKernel.InstalledPosterior
