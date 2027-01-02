import ReaderCommonSeven2752
import Uniform2752NonceTagProjection

/-! ReaderLiveTagProjection2752.md. Keep all preimages in the test domain. -/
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

local notation "Key" => T.B × ReaderLeaf.DeskKey
local notation "seven" => fun _ : Key => (7 : Fin 14)

open _root_.Alias29.U2754.Images (RawTable)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open Uniform2754.Compiler.Channel Uniform2754.Compiler.Channel.Live

local notation "xs" => fun z : LiveGrid => family (idx z)
local notation "pre" => fun z : LiveGrid => seededPaidPrefix a Q input (idx z)
local notation "need" => fun z : LiveGrid =>
  gridCovered a Q input b₀ desks d f menu point complete seven
    (sharedSevenTargets a Q input b₀ desks d f menu point complete) z.val
local notation "fee" => sharedInstalledFee a Q input b₀ desks d f menu point complete

theorem shared_grid_inhabited : Nonempty LiveGrid := by
  obtain ⟨i⟩ := seeded_index_nonempty a Q input S.P
  let g := seededGridPoint a Q input S.P b₀ i
  exact ⟨⟨(g.carrier.val,g.halves),g.carrier.property⟩⟩

theorem shared_grid_atom_function :
    paidAtom Q xs pre = obs := by
  funext z
  exact sharedGridCopy_atom a Q input b₀ desks d f menu point complete z

theorem shared_grid_row_test (test : sevenGridTest a Q input b₀ desks d f menu point complete) :
    ReaderLeaf.rowTest programs a (Q - 2) leafs
      (fun z : LiveGrid => (family (idx z)).tag) (fun z => (family (idx z)).game)
      (paidAtom Q xs pre) need seven fee := by
  rw [shared_grid_atom_function a Q input b₀ desks d f menu point complete]
  exact test

def liveProjectionResult : Prop :=
  letI := S.memberTab
  TagProjectionResult S.d (bank a Q) Q xs (seededRecord a Q input) desks pre need seven fee

theorem live_projection
    (matched : deskMatchesGrid a Q input b₀ desks d f menu point complete)
    (test : sevenGridTest a Q input b₀ desks d f menu point complete) :
    liveProjectionResult a Q input b₀ desks d f menu point complete := by
  letI := S.memberTab
  refine installed_tag_projection S.d (bank a Q) Q xs (seededRecord a Q input) desks
    pre need seven fee ?_ ?_ (shared_grid_inhabited a Q input b₀ desks d f menu point complete)
    ?_ (shared_grid_row_test a Q input b₀ desks d f menu point complete test)
  · intro z
    exact seededCopies_originalAlignment a Q input b₀ desks (idx z)
  · intro z
    exact seededCopies_observed a Q input b₀ desks d f menu (idx z)
  · intro z
    exact matched (idx z)

theorem installed_live_projection (hQ : 6 ≤ Q)
    (policy : RawTable → Coins → Uniform2754.Compiler.History images2752.sizes → Query → Bool)
    (bids : T.B → List (Entry images2752.sizes) → Query → Bid)
    (initial : T.B → Desk images2752.sizes) :
    let base := withReleasePolicy a Q input d policy
    ∃ p : T.B → Desk images2752.sizes,
      deskMatchesGrid a Q input b₀ p base f menu point complete ∧
      liveProjectionResult a Q input b₀ p base f menu point complete := by
  intro base
  obtain ⟨p,_,matched,test⟩ :=
    installed_seven_grid a Q input b₀ d f menu point complete hQ policy bids initial
  exact ⟨p,matched,live_projection a Q input b₀ p base f menu point complete matched test⟩

#print axioms installed_live_projection
#print axioms shared_grid_inhabited
#print axioms shared_grid_atom_function
#print axioms shared_grid_row_test
#print axioms live_projection
end
end Uniform2752.Reader.ConcreteKernel.InstalledPosterior
