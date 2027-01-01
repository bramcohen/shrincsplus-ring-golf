import Uniform2752NonceJointBids
import Uniform2752NonceTightEdge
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

def totalAt (i : I) : ℚ :=
  feeTotal ((P (tag i)).stream pg a q (game i) (atom i)) (fun k => r (tag i,k))

def fullFee := totalAt pg a q P tag game atom (fun _ => 7)

theorem total_paid (i : I) :
    ((assigned P r (fun _ _ => False) (tag i)).paidTag pg a q).rateSum (game i) (atom i) =
      totalAt pg a q P tag game atom r i := by
  unfold ServiceTag.rateSum totalAt feeTotal
  apply sum_congr rfl
  intro j _
  exact fee_at (P (tag i)).desk (fun k => r (tag i,k)) (fun _ _ => False)
    ((P (tag i)).stream pg a q (game i) (atom i)) (atom i).2.2 (Suffix.idx j)

theorem total_bound (ok : rowTest pg a q P tag game atom need r cost) (i : I) :
    cost i ≤ fullFee pg a q P tag game atom i :=
  ((ok.2.1 i).trans (le_of_eq (total_paid pg a q P tag game atom r i))).trans
    (total_le ((P (tag i)).stream pg a q (game i) (atom i)) (fun k => r (tag i,k)))

#print axioms total_paid
#print axioms total_bound
end ReaderLeaf
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
