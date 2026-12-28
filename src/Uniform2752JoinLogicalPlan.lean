import Uniform2752JoinSites
import Uniform2752JoinLeafOrigin

/-! Construct the sweep plan from the logical tree. Internal charges
count allocated slots across both passes. Tip charges count all slots
at the layer's fixed number of blocks per slot. -/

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

theorem Site.lengths {x : Shape} (site : Site l q T f j x) (lo : 2 ≤ j) :
    let result := (scan T f).run (JoinWrite.table q) j x
    result.first.length ≤ capacity l j ∧ result.batch.length ≤ capacity l j := by
  have sched := site.schedule
  cases x with
  | leaf n =>
    simp only [scheduled,decide_eq_true_eq] at sched
    simp [Rules.run,sched.2]
  | join m n c x y =>
    simp only [scheduled,Bool.and_eq_true,decide_eq_true_eq] at sched
    have eq : c = capacity l j := sched.1.1.2.2.resolve_left (by omega)
    simp only [Rules.run,Runs.keep,eq]
    exact ⟨List.length_take_le _ _,List.length_take_le _ _⟩

def CleanHeap.child (h : CleanHeap l q T f) (i : Nat) : Child :=
  if valid : 2 ≤ i ∧ i < count l then
    ((h.site (by omega) valid.2).node valid.1).output (start l i)
  else
    ((h.site (j := 2) (by decide) (by cases l <;> decide)).node le_rfl).output (start l 2)

def CleanHeap.plan (h : CleanHeap l q T f) : Plan where
  child := h.child
  label i := modulus l (i/2)
  charge i := if count l/2 ≤ i then capacity l i * Tip.blocks l
    else (JoinAction.slots (h.child i)).length

theorem CleanHeap.child_eq (h : CleanHeap l q T f) {x : Shape}
    (lo : 2 ≤ j) (hi : j < count l) (eq : atShape l j = x)
    (node : Node T f (JoinWrite.table q) j x) :
    h.plan.child j = node.output (start l j) := by
  subst x
  change h.child j = _
  rw [CleanHeap.child,dif_pos ⟨lo,hi⟩]

theorem CleanHeap.label (h : CleanHeap l q T f) (j : Nat) :
    h.plan.label j = modulus l (j/2) := rfl

#print axioms Site.lengths
#print axioms CleanHeap.child_eq
#print axioms CleanHeap.label
end
end Alias29.U2752.JoinSweep
