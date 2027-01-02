import Uniform2752NonceJointBids
import Uniform2752ReaderBill
import Uniform2752ReaderPanels

/-! VisibleJointProjection2752. -/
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

namespace Visible
variable (M : Target (B × DeskKey))

def feasible (k : B × DeskKey) (b : Bid) : Prop :=
  b.row = r k ∧ b.active = true ∧ FitsRow b.row b.target ∧ ∀ w, M k w → b.target w

def balanced (k : B × DeskKey) (b : Bid) : Prop :=
  b.rate = Outer.Joint.ExtMeter.actionTable2752 (r k)

def markedAt (k : B × DeskKey) (b : Bid) : Prop :=
  ∀ w, M k w → b.target w

theorem local_choice (fit : Admissible r M) (k : B × DeskKey) :
    ∃ b, feasible r M k b :=
  ⟨⟨r k,true,M k⟩,rfl,rfl,fit k,fun _ h => h⟩

theorem local_fields (k : B × DeskKey) (b : Bid) (h : feasible r M k b) :
    balanced r k b ∧ markedAt M k b := by
  refine ⟨?_,h.2.2.2⟩
  unfold balanced Bid.rate
  rw [h.1,h.2.1] <;> rfl

theorem normalizeBid (k : B × DeskKey) (b : Bid) (h : feasible r M k b) :
    b = ⟨r k,true,b.target⟩ := by
  rw [← h.1,← h.2.1]

variable (A : B × DeskKey → Bid)

theorem all_choices (fee : pays pg a q tag game atom cost (assigned P r (fun _ _ => False)))
    (cov : Covers (markEdge pg a q P tag game atom need r) M)
    (ok : ∀ k, feasible r M k (A k)) :
    fitsBids A ∧ pays pg a q tag game atom cost (bidding P A) ∧
      marks pg a q tag game atom need (bidding P A) := by
  let T : Target (B × DeskKey) := fun k => (A k).target
  have fit : Admissible r T := by
    intro k
    rw [← (ok k).1]
    exact (ok k).2.2.1
  have hit : Covers (markEdge pg a q P tag game atom need r) T := by
    intro i
    obtain ⟨k,w,e,m⟩ := cov i
    exact ⟨k,w,e,(ok k).2.2.2 w m⟩
  have eq : bidding P A = assigned P r T := by
    have hA : A = fun k => (⟨r k,true,T k⟩ : Bid) :=
      funext fun k => normalizeBid r M k (A k) (ok k)
    exact congrArg (bidding P) hA
  rw [eq]
  exact ⟨fun k => (ok k).2.2.1,
    (pays_iff pg a q P tag game atom r cost (fun _ _ => False) T).mp fee,
    (coverage_iff pg a q P tag game atom need r T fit).mpr hit⟩

#print axioms local_choice
#print axioms local_fields
#print axioms normalizeBid
#print axioms all_choices
end Visible
end ReaderLeaf
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
