import Uniform2752NonceTightAllocation
import Uniform2752ReaderBill
import Uniform2752ReaderPanels

/-! NonceTightFees2752. -/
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

open Outer.Joint.ExtMeter

theorem tight_fees_iff (sat : saturated pg a q P tag game atom need cost) :
    (∃ A, fitsBids A ∧ pays pg a q tag game atom cost (bidding P A) ∧
      marks pg a q tag game atom need (bidding P A)) ↔
    (∀ i, cost i ≤ fullFee pg a q P tag game atom i) ∧
      Allocation (fun _ => 7) (markEdge pg a q P tag game atom need (fun _ => 7)) := by
  rw [joint_bids_iff pg a q P tag game atom need cost]
  constructor
  · rintro ⟨v,ok⟩
    exact ⟨total_bound pg a q P tag game atom need v cost ok,
      tight_allocation pg a q P tag game atom need v cost ok sat⟩
  · rintro ⟨fee,alloc⟩
    refine ⟨fun _ => 7,fun _ => by decide,?_,alloc⟩
    intro i
    exact (fee i).trans (le_of_eq (total_paid pg a q P tag game atom (fun _ => 7) i).symm)

#print axioms tight_fees_iff
end ReaderLeaf
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
