import Uniform2752NonceJointRates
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

theorem sufficient_rows (ok : rowTest pg a q P tag game atom need r cost) :
    ∃ A, fitsBids A ∧ pays pg a q tag game atom cost (bidding P A) ∧
      marks pg a q tag game atom need (bidding P A) := by
  obtain ⟨T,fit,hit⟩ := (mark_feasible_iff pg a q P tag game atom need r).mpr ok.2.2
  exact ⟨fun k => ⟨r k,true,T k⟩,fit,
    (pays_iff pg a q P tag game atom r cost (fun _ _ => False) T).mp ok.2.1,hit⟩

theorem joint_bids_iff :
    (∃ A, fitsBids A ∧ pays pg a q tag game atom cost (bidding P A) ∧
      marks pg a q tag game atom need (bidding P A)) ↔
    ∃ v, rowTest pg a q P tag game atom need v cost := by
  constructor
  · rintro ⟨A,fit,fee,hit⟩
    exact ⟨_,necessary_rows pg a q P tag game atom need cost A fit fee hit⟩
  · rintro ⟨v,ok⟩
    exact sufficient_rows pg a q P tag game atom need v cost ok

theorem joint_charge (ok : rowTest pg a q P tag game atom need r cost) :
    ∃ A, (∀ b, Priced (bidding P A b).desk.quote) ∧ ∀ i,
      castQ (4*floorQ + (cost i + ind (need i))) ≤ castQ (4*floorQ) +
        ((bidding P A (tag i)).paidTag pg a q).bill (game i) (atom i) := by
  obtain ⟨A,fit,fee,hit⟩ := sufficient_rows pg a q P tag game atom need r cost ok
  exact ⟨A,bid_priced P A fit,fun i =>
    ((bidding P A (tag i)).paidTag pg a q).charge_bill (game i) (atom i) (hit i) (fee i)⟩

#print axioms sufficient_rows
#print axioms joint_bids_iff
#print axioms joint_charge
end ReaderLeaf
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
