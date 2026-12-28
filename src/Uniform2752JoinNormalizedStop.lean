import Uniform2752JoinHistory
import Uniform2752JoinInitialTip
import Uniform2752JoinRun

/-! On the clean heap the normalized physical children coincide
with the two runs used by the logical recovery event. -/

namespace Alias29.U2752.JoinSweep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (base addr lists count count_le list_span capacity modulus Fields)
open TopBatch (w read small)
open Uniform2752.JoinHeap Uniform2752.JoinProducer
open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (layer)
open Uniform2752.JoinRows (layout)
open Uniform2752.JoinClean (NoTwins scan)
open Uniform2752.Trees (Shape)
open JoinNode (Node Match)
open JoinRecover (Child)
open Signer.Scan.Attached.Route.LowerCall
open TopBatch.Next (Layout)
open Uniform2752.JoinReplay (Rules Runs)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 19000

variable {l : Layer} {s : MachineState} {j : Nat}
variable {T : Tree} {f : Tree.Prepare} {q : Hash}

def remainingPairs (p : Plan) (l : Layer) (r : Nat) :=
  (Uniform2752.JoinReuse.rows (rootTest p l) (vector (p.child 2)) (vector (p.child 3))).filter
    (Uniform2752.JoinOffers.fresh r)

theorem root_out (l : Layer) :
    (atShape l 1).out = (LowerFrames.offers l).toNat := by
  rw [atShape,if_pos (by decide)]
  cases l <;> rfl

theorem CleanHeap.stopped (h : CleanHeap l q T f) (r : Nat)
    (short : (prior h.plan l r).length + (remainingPairs h.plan l r).length <
      (LowerFrames.offers l).toNat) :
    Uniform2752.JoinRun.stopped T f (JoinWrite.table q) 1 (Uniform2752.JoinRows.layout T.layer) := by
  have root : Uniform2752.JoinRows.layout T.layer = atShape l 1 := by rw [atShape,if_pos (by decide),h.layerEq]
  rw [root]
  have hi : 3 < count l := by cases l <;> decide
  have site := h.site (j := 1) le_rfl (by omega)
  have width := root_out l
  cases eq : atShape l 1 with
  | leaf n =>
    have bad := site.schedule
    rw [eq,scheduled,decide_eq_true_eq] at bad
    omega
  | join m n c x y =>
    rw [eq] at site width
    change c = _ at width
    have sched := site.schedule
    simp only [scheduled,Bool.and_eq_true,decide_eq_true_eq] at sched
    obtain ⟨dx,py⟩ := at_children le_rfl eq
    obtain ⟨left,right⟩ := site.children
    have lEq := h.child_eq (by omega) (by omega) dx (left.node (by omega))
    have rEq := h.child_eq (by omega) hi py (right.node (by omega))
    change h.plan.child 2 = _ at lEq
    change h.plan.child 3 = _ at rEq
    rw [prior,remainingPairs,rootTest,lEq,rEq,← sched.1.1.2.1,← width] at short
    rw [Uniform2752.JoinRun.stopped]
    apply Uniform2752.JoinRun.Exhausted.lower r
    rw [Uniform2752.JoinOffers.offers,List.length_append]
    exact short

#print axioms CleanHeap.stopped
end
end Alias29.U2752.JoinSweep
