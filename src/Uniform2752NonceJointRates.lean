import Uniform2752NonceMarkFamily
import Uniform2752ReaderBill
import Uniform2752ReaderPanels

/-! NonceJointBids2752. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows RateAudit Finset Counter92
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (emptyCore)
open _root_.Alias29.U2754.Digest (Answer)
open Stopped Stopped.Reader Projection _root_.Alias29.TableRun
open Uniform2754.Compiler Uniform2754.Compiler.Tape
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ind)


open _root_.Alias29.Contest (Programs)
open _root_.Alias29.U2752 (images2752)
open ReaderService
namespace ReaderLeaf
variable (p : ReaderLeaf) (pg : Programs images2752.sizes)
    (a : ShrincsGolf.Adversary images2752.sizes) (q : ℕ)
    (g : Game Answer) (u : ReaderAtom q)

open ReaderService.MarkCapacity

variable {I B : Type} (P : B → ReaderLeaf) (tag : I → B)
    (game : I → Game Answer) (atom : I → ReaderAtom q)
    (need : I → Prop) (r : B × DeskKey → Fin 14)


variable (cost : I → ℚ)

def pays (V : B → ReaderLeaf) : Prop :=
  ∀ i, cost i ≤ ((V (tag i)).paidTag pg a q).rateSum (game i) (atom i)

def marks (V : B → ReaderLeaf) : Prop :=
  ∀ i, need i → ((V (tag i)).paidTag pg a q).marked (game i) (atom i)

def smallRows : Prop := ∀ k, r k ∈ ({11,7,9,4,12,13} : Finset (Fin 14))

variable (A : B × DeskKey → Bid)

def fitsBids : Prop := ∀ k, FitsRow (A k).row (A k).target

def bidding (b : B) : ReaderLeaf :=
  {P b with desk := {(P b).desk with bid := fun es y => A (b,es,y)}}

theorem bid_priced (fit : fitsBids A) (b : B) : Priced (bidding P A b).desk.quote :=
  fun es _ y => fit (b,es.map unpackEntry,y)

theorem pays_iff (T U : Target (B × DeskKey)) :
    pays pg a q tag game atom cost (assigned P r T) ↔
      pays pg a q tag game atom cost (assigned P r U) := by
  unfold pays
  apply forall_congr'
  intro i
  have eq : ((assigned P r T (tag i)).paidTag pg a q).rateSum (game i) (atom i) =
      ((assigned P r U (tag i)).paidTag pg a q).rateSum (game i) (atom i) :=
    fee_independent (P (tag i)) pg a q (game i) (atom i) (fun k => r (tag i,k))
      (fun k => T (tag i,k)) (fun k => U (tag i,k))
  exact iff_of_eq (congrArg (cost i ≤ ·) eq)

def rowTest : Prop :=
  smallRows r ∧ pays pg a q tag game atom cost (assigned P r (fun _ _ => False)) ∧
    Allocation r (markEdge pg a q P tag game atom need r)

theorem necessary_rows (fit : fitsBids A)
    (fee : pays pg a q tag game atom cost (bidding P A))
    (hit : marks pg a q tag game atom need (bidding P A)) :
    rowTest pg a q P tag game atom need (fun k => SixBids.row (A k).row) cost := by
  let v := fun k => SixBids.row (A k).row
  let T := fun k => (A k).target
  have ok : Admissible v T := fun k => (SixBids.promote_ok (a := A k) (fit k)).after
  have cmp (i : I) := sixComparison (bidding P A (tag i)) pg a q (game i) (atom i)
    (bid_priced P A fit (tag i))
  refine ⟨fun k => (SixBids.rows (A k).row).1,?_,?_⟩
  · apply (pays_iff pg a q P tag game atom v cost T (fun _ _ => False)).mp
    exact fun i => (fee i).trans (cmp i).1
  · apply (mark_feasible_iff pg a q P tag game atom need v).mp
    exact ⟨T,ok,fun i n => (cmp i).2.mp (hit i n)⟩

#print axioms bid_priced
#print axioms pays_iff
#print axioms necessary_rows
end ReaderLeaf
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
