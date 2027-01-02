import ReaderRingAgreement2752
import ReaderWeightedRowSeven2752

/-! Transport the desk to its own grid. See ReaderCommonSeven2752.md. -/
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

local notation "Key" => T.B × ReaderLeaf.DeskKey
local notation "seven" => fun _ : Key => (7 : Fin 14)

open _root_.Alias29.U2754.Images (RawTable)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open Uniform2754.Compiler.Channel Uniform2754.Compiler.Channel.Live

theorem seeded_game_desk_independent (p : T.B → Desk images2752.sizes) :
    seededGame a Q input desks b₀ = seededGame a Q input p b₀ := by
  funext e
  rfl

theorem seeded_copies_desk_independent (p : T.B → Desk images2752.sizes) :
    family = seededCopies a Q input b₀ p := by
  unfold seededCopies
  rw [seeded_game_desk_independent a Q input b₀ desks p]

theorem seeded_pin_desk_independent (p : T.B → Desk images2752.sizes) :
    seededPinnedData a Q input desks b₀ d menu = seededPinnedData a Q input p b₀ d menu := by
  unfold seededPinnedData seededPosteriorData
  rw [seeded_game_desk_independent a Q input b₀ desks p]

def deskMatchesGrid : Prop :=
  letI := S.memberTab
  ∀ i, (paidCopy S.d (bank a Q) Q (family i)).Matches (leafs (family i).tag).desk

def sevenGridTest : Prop :=
  ReaderLeaf.rowTest pg a (Q - 2) leafs
    (fun z : LiveGrid => (family (idx z)).tag) (fun z => (family (idx z)).game) obs
    (fun z : LiveGrid => gridCovered a Q input b₀ desks d f menu point complete seven
      (sharedSevenTargets a Q input b₀ desks d f menu point complete) z.val)
    seven (sharedInstalledFee a Q input b₀ desks d f menu point complete)

local notation "Policy" => RawTable → Coins → Uniform2754.Compiler.History images2752.sizes → Query → Bool
local notation "Bids" => T.B → List (Entry images2752.sizes) → Query → Bid
local notation "pool" => fun p => sharedData input (seededPinnedData a Q input p b₀ d menu)
  (pinnedReads f) (bank a Q) Q (seededPaidTag a Q input b₀) (seededPaidAccepted a Q input)

theorem common_seven_grid (hQ : 6 ≤ Q)
    {policy : Policy}
    (factor : ∀ t : SeededMember a Q input, d.release t =
      policy t.val.2.1.1 (coinAt T a D
        (Tp (min 4 (Q - 2)) × Fin (decoded a Q input).N) t.val))
    (bids : Bids) (initial : T.B → Desk images2752.sizes) :
    ∃ p : T.B → Desk images2752.sizes, (∀ b, (p b).bid = bids b) ∧
      deskMatchesGrid a Q input b₀ p d f menu point complete ∧
      sevenGridTest a Q input b₀ p d f menu point complete := by
  letI := seededMemberTab a Q input
  obtain ⟨p,sel,bid,ok⟩ :=
    seeded_shared_common_desk a Q input b₀ initial d f menu factor bids
  have tagDesk (b : T.B) : (tagLeaf (seededRecord a Q input) p b).desk = p b := by
    change {p b with selector := (seededRecord a Q input b).selector} = p b
    rw [← sel b]
  have same : (pool) initial = (pool) p := by
    dsimp only
    rw [seeded_pin_desk_independent a Q input b₀ initial d menu p]
  have matched : deskMatchesGrid a Q input b₀ p d f menu point complete := by
    intro inst i
    let x := seededCopies a Q input b₀ p i
    change (paidCopy ((pool) p) (bank a Q) Q x).Matches
      (tagLeaf (seededRecord a Q input) p x.tag).desk
    rw [tagDesk]
    unfold x
    rw [← same, ← seeded_copies_desk_independent a Q input b₀ initial p]
    exact ok i
  exact ⟨p,bid,matched,shared_seven_test a Q input b₀ p d f menu point complete hQ matched⟩

def withReleasePolicy (policy : Policy) : DirectData (SeededMember a Q input) :=
  {d with release := fun t => policy t.val.2.1.1 (coinAt T a D
    (Tp (min 4 (Q - 2)) × Fin (decoded a Q input).N) t.val)}

theorem installed_seven_grid (hQ : 6 ≤ Q) (policy : Policy) (bids : Bids)
    (initial : T.B → Desk images2752.sizes) :
    let base := withReleasePolicy a Q input d policy
    ∃ p : T.B → Desk images2752.sizes, (∀ b, (p b).bid = bids b) ∧
      deskMatchesGrid a Q input b₀ p base f menu point complete ∧
      sevenGridTest a Q input b₀ p base f menu point complete := by
  intro base
  exact common_seven_grid a Q input b₀ base f menu point complete hQ
    (policy := policy) (fun _ => rfl) bids initial

#print axioms seeded_game_desk_independent
#print axioms seeded_copies_desk_independent
#print axioms seeded_pin_desk_independent
#print axioms common_seven_grid
#print axioms installed_seven_grid
end
end Uniform2752.Reader.ConcreteKernel.InstalledPosterior
