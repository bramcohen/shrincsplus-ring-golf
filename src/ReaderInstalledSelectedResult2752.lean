import R9aPaymentChain2752
import SignLogSelectedCells2752

/-! See ReaderInstalledProducer2752 §53. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Alias29.U2752.KeygenPath (queryTrace)
open Attached (Layer lower)
open Attached.Route (row)
open Uniform2752.Digest (Place)
open Uniform2752.SignRows (AddressStages)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
open scoped Classical
noncomputable section

variable {x y : Paid} {l : Layer} {b c t v : MachineState}
    {a d e : Lower.Pairs} {qs rs : List Query}

theorem selectedLeafResult {L : Type} (f : L → Place) (j i : L) (x : Paid) (l : Layer)
    (hit : (evalWithAnswerFn x.h (run x.v l (input x l) (f j))).1.pc = successPC l)
    (same : queryTrace x.h (run x.v l (input x l) (f i)) =
      queryTrace x.h (run x.v l (input x l) (f j))) :
    (evalWithAnswerFn x.h (AddressStages.selectLeaf
      (fromLeaf (fun k => run x.v l (input x l) (f k)) j l) i)).2 =
      (true,readTarget (evalWithAnswerFn x.h (run x.v l (input x l) (f i))).1) := by
  have eq := leaf_eval (fun k => run x.v l (input x l) (f k)) j i l x.h
    (Issue.trace_subset _ (fun _ mem => same ▸ mem))
  rw [eq]
  simp [hit]

theorem selectedResult
    (left : Selected x.h x.v l (input x l) (baseAt x.p l) (baseAt x.p l) b a qs)
    (right : Selected x.h x.v l (input x l) (chosenAt x.p l) x.p t d qs) :
    (result x l).2 = (true,readTarget (evalWithAnswerFn x.h
      (run x.v l (input x l) (chosenAt x.p l))).1) := by
  have hit := left.finish.1
  have same := right.finish.2.1.trans left.finish.2.1.symm
  cases l with
  | ht2 => exact selectedLeafResult (fun z => (0,0,z,x.p.2.2.2)) 0 x.p.2.2.1 x .ht2 hit same
  | ht1 => exact selectedLeafResult (fun z => (0,z,x.p.2.2)) 0 x.p.2.1 x .ht1 hit same
  | ht0 => exact selectedLeafResult (fun z => (z,x.p.2)) 0 x.p.1 x .ht0 hit same

theorem selectedAcross (place : x.p = y.p)
    (bx : Selected x.h x.v l (input x l) (baseAt x.p l) (baseAt x.p l) b a qs)
    (cx : Selected x.h x.v l (input x l) (chosenAt x.p l) x.p t d qs)
    (by' : Selected y.h y.v l (input y l) (baseAt y.p l) (baseAt y.p l) c e rs)
    (cy : Selected y.h y.v l (input y l) (chosenAt y.p l) y.p v d rs)
    (cells : SameCells l x.p t v d) :
    (result x l).2 = (result y l).2 := by
  rw [selectedResult bx cx,selectedResult by' cy]
  rw [← place] at cy ⊢
  have path : Issue.Descent (lower l) (row x.p l) d d t v :=
    ⟨cx.pathData.trail,cy.pathData.trail,rfl,cells.link,cells.lo,cells.hi⟩
  exact congrArg (Prod.mk true) (path.target cx.finish.2.2 cy.finish.2.2)

#print axioms selectedLeafResult
#print axioms selectedResult
#print axioms selectedAcross
end
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment
