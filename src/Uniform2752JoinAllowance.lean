import Uniform2752JoinInitialTip

/-! Upper bound for HASH blocks in all nonroot producers. The two
lists can each occupy one capacity. A tip emits one list at its
layer's single or double HASH price. -/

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

def allowance (l : Layer) (i : Nat) :=
  capacity l i * (if count l/2 ≤ i then Tip.blocks l else 2)

def producerLimit (l : Layer) := LowerFrames.choose l 186716 203040 202128

set_option maxHeartbeats 8000000 in
theorem allowance_total (l : Layer) : cost (allowance l) (count l-2) = producerLimit l := by
  cases l <;> decide +kernel

local instance allowanceEq : DecidableEq Uniform2752.JoinPackets.Body := Classical.typeDecidableEq _

private theorem cells_le {X : Type} [DecidableEq X] (x y : List X) :
    (Uniform2752.JoinStore.cells x y).length ≤ x.length + y.length := by
  rw [Uniform2752.JoinStore.cells,List.length_append]
  exact Nat.add_le_add_left (List.length_filter_le _ _) _

theorem CleanHeap.charge_le (h : CleanHeap l q T f) (lo : 2 ≤ j) (hi : j < count l) :
    h.plan.charge j ≤ allowance l j := by
  change (if count l/2 ≤ j then capacity l j * Tip.blocks l else
    (JoinAction.slots (h.child j)).length) ≤ _
  unfold allowance
  split
  · exact le_rfl
  · have site := h.site (by omega) hi
    have len := site.lengths lo
    have left : (h.child j).first.length ≤ capacity l j := by
      rw [CleanHeap.child,dif_pos ⟨lo,hi⟩];exact len.1
    have right : (h.child j).batch.length ≤ capacity l j := by
      rw [CleanHeap.child,dif_pos ⟨lo,hi⟩];exact len.2
    rw [JoinAction.slots,Nat.mul_two]
    exact le_trans (cells_le _ _) (Nat.add_le_add left right)

theorem CleanHeap.cost_le (h : CleanHeap l q T f) :
    cost h.plan.charge (count l-2) ≤ producerLimit l := by
  rw [← allowance_total]
  have bound (n : Nat) (le : n+2 ≤ count l) :
      cost h.plan.charge n ≤ cost (allowance l) n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [cost,cost]
      exact Nat.add_le_add (h.charge_le (by omega) (by omega)) (ih (by omega))
  have : 2 ≤ count l := by cases l <;> decide
  exact bound _ (by omega)

#print axioms allowance_total
#print axioms CleanHeap.cost_le
end
end Alias29.U2752.JoinSweep
