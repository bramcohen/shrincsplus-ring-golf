import Uniform2752JoinLogicalPlan

/-! Instantiate a physical replay layout for an empty internal node
using its actual first length and the two completed batch lengths. -/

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
variable {t : MachineState}

theorem CleanHeap.initial_inner (h : CleanHeap l q T f)
    (ready : LowerFrames.Ready l s t) (tree : s.getMem 0xb2008 = T.tree)
    (lo : 2 ≤ j) (hi : j < count l) {m n c : Nat} {x y : Shape}
    (eq : atShape l j = .join m n c x y) : Suspended h.plan l q t T f j := by
  have site := h.site (by omega) hi
  rw [eq] at site
  have sched := site.schedule
  simp only [scheduled,Bool.and_eq_true,decide_eq_true_eq] at sched
  obtain ⟨innerPos,routing,cap⟩ := sched.1.1
  have width := cap.resolve_left (by omega)
  have high : 2*j+1 < count l := by omega
  obtain ⟨left,right⟩ := site.children
  obtain ⟨g,idx,prior,rows,cols,bounds⟩ := allocation lo high (site.lengths lo).1
    (left.lengths (by omega)).2 (right.lengths (by omega)).2
  have cg := width.trans idx.cap.symm
  rw [cg] at site eq prior
  have model : Match g T f (JoinWrite.table q) j m n x y := ⟨site.node lo,rows,cols,prior⟩
  have child : h.plan.child j = model.node.output g.a := by
    rw [idx.slots];exact h.child_eq lo hi eq model.node
  obtain ⟨dx,py⟩ := at_children (by omega) eq
  have started := empty_list (ready.read j (by omega) hi) hi
  have valid : j < leaves T.layer := by rw [h.layerEq];have := layer_count l;omega
  have fixed := initial_fixed ready lo innerPos
  rw [inner_header h.layerEq (by omega) innerPos] at fixed
  refine ⟨.inner (out := []) model site.size valid idx high child rfl ?_
    (h.child_eq (by omega) (by omega) dx model.node.left) ?_
    (h.child_eq (by omega) high py model.node.right) ?_ bounds ?_ fixed
    (initial_parked started _ _ _ _),by intro;omega⟩
  · change (if count l/2 ≤ j then capacity l j * Tip.blocks l else
        (JoinAction.slots (h.plan.child j)).length) = _
    rw [if_neg (by omega),child];rfl
  · rw [h.label,show 2*j/2 = j by omega,routing]
  · rw [h.label,show (2*j+1)/2 = j by omega,routing]
  · rw [ready.index,tree,producer_tree]

#print axioms CleanHeap.initial_inner
end
end Alias29.U2752.JoinSweep
