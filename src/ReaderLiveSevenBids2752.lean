import ReaderLiveTagProjection2752
import Uniform2752NonceVisiblePrices

/-! ReaderLiveSevenBids2752.md. The exact targets are preserved. -/
namespace Uniform2752.Reader.ConcreteKernel.InstalledPosterior

open ShrincsGolf Finset
open Short2755.Windows (floorQ)
open _root_.Alias29.U2752 (SignerLog legacy2752 images2752)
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
open CappedWriter (programs)
open scoped Classical

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 26000
set_option synthInstance.maxHeartbeats 240000

variable (a : Adversary SignerLog.sub.sizes) (Q : ℕ) (input : Input legacy2752.sizes .sign)
    (b₀ : (seededTags a Q input).B)
    (desks : (seededTags a Q input).B → Desk images2752.sizes)
    (d : DirectData (SeededMember a Q input)) (f : OwnerInputs (SeededMember a Q input))
    (menu : Menu Supplier.Var) (point : PointOwner) (complete : SignerLog.sub.Completeness)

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
open Channel Channel.Live

local notation "xs" => fun z : LiveGrid => family (idx z)
local notation "pre" => fun z : LiveGrid => seededPaidPrefix a Q input (idx z)
local notation "need" => fun z : LiveGrid =>
  gridCovered a Q input b₀ desks d f menu point complete seven
    (sharedSevenTargets a Q input b₀ desks d f menu point complete) z.val
local notation "fee" => sharedInstalledFee a Q input b₀ desks d f menu point complete

local notation "chosen" => sharedSevenTargets a Q input b₀ desks d f menu point complete
local notation "tagAt" => fun z : LiveGrid => (family (idx z)).tag
local notation "gameFor" => fun z : LiveGrid => (family (idx z)).game
local notation "atomFor" => paidAtom Q xs pre

def liveSevenBid (k : Key) : Bid := ⟨7,true,chosen k⟩

local notation "bids" => liveSevenBid a Q input b₀ desks d f menu point complete

theorem live_seven_feasible (k : Key) :
    ReaderLeaf.Visible.feasible seven chosen k (bids k) :=
  ⟨rfl,rfl,shared_seven_fit a Q input b₀ desks d f menu point complete k,fun _ h => h⟩

theorem live_seven_full_price (k : Key) :
    ReaderLeaf.Visible.balanced seven k (bids k) ∧
    ReaderLeaf.Visible.markedAt chosen k (bids k) ∧ (bids k).rate.fee = floorQ := by
  obtain ⟨bal,hit⟩ := ReaderLeaf.Visible.local_fields seven chosen k (bids k)
    (live_seven_feasible a Q input b₀ desks d f menu point complete k)
  refine ⟨bal,hit,?_⟩
  unfold ReaderLeaf.Visible.balanced at bal
  rw [bal]
  exact row7_fee_eq_floorQ

theorem live_seven_marks :
    ReaderLeaf.marks pg a (Q - 2) tagAt gameFor atomFor need (ReaderLeaf.bidding leafs bids) := by
  intro z required
  obtain ⟨_,cover⟩ := required
  exact (copyCovered_iff a Q input b₀ desks seven chosen
    (shared_seven_fit a Q input b₀ desks d f menu point complete) (idx z)).mp cover

theorem live_seven_edges :
    Covers (ReaderLeaf.markEdge pg a (Q - 2) leafs tagAt gameFor atomFor need seven) chosen := by
  apply (ReaderLeaf.coverage_iff pg a (Q - 2) leafs tagAt gameFor atomFor need seven chosen
    (shared_seven_fit a Q input b₀ desks d f menu point complete)).mp
  exact live_seven_marks a Q input b₀ desks d f menu point complete

theorem live_seven_pays (test : sevenGridTest a Q input b₀ desks d f menu point complete) :
    ReaderLeaf.pays pg a (Q - 2) tagAt gameFor atomFor fee (ReaderLeaf.bidding leafs bids) := by
  have row := shared_grid_row_test a Q input b₀ desks d f menu point complete test
  exact (ReaderLeaf.pays_iff pg a (Q - 2) leafs tagAt gameFor atomFor seven fee
    (fun _ _ => False) chosen).mp row.2.1

theorem live_seven_joint (test : sevenGridTest a Q input b₀ desks d f menu point complete) :
    ReaderLeaf.fitsBids bids ∧
    ReaderLeaf.pays pg a (Q - 2) tagAt gameFor atomFor fee (ReaderLeaf.bidding leafs bids) ∧
    ReaderLeaf.marks pg a (Q - 2) tagAt gameFor atomFor need (ReaderLeaf.bidding leafs bids) :=
  ⟨shared_seven_fit a Q input b₀ desks d f menu point complete,
    live_seven_pays a Q input b₀ desks d f menu point complete test,
    live_seven_marks a Q input b₀ desks d f menu point complete⟩

#print axioms live_seven_feasible
#print axioms live_seven_full_price
#print axioms live_seven_marks
#print axioms live_seven_edges
#print axioms live_seven_pays
#print axioms live_seven_joint
end
end Uniform2752.Reader.ConcreteKernel.InstalledPosterior
