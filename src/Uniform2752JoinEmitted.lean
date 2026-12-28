import Uniform2752JoinLowerPiece

/-! Remaining plan cost plus the exact weighted delivered counts
equals the initial producer budget, even at a suspended cursor. -/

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


variable {plan : Plan}

def emitted (l : Layer) (s : MachineState) (j : Nat) :=
  delivered s l j * (if count l/2 ≤ j then Tip.blocks l else 1)

local instance : DecidableEq Uniform2752.JoinPackets.Body := Classical.typeDecidableEq _

theorem CleanHeap.emitted_at (h : CleanHeap l q T f)
    (same : plan.child = h.plan.child) (snap : Snapshot plan l q s T f j) :
    plan.charge j + emitted l s j = h.plan.charge j := by
  change _ = if count l/2 ≤ j then capacity l j * Tip.blocks l else
    (JoinAction.slots (h.plan.child j)).length
  unfold emitted
  have size := snap.expose.size
  cases snap with
  | @tip n x shape node le childEq label price cut frame early triple data =>
    have num : delivered s l j = n := by unfold delivered;rw [frame.last];omega
    rw [price,num,if_pos cut,if_pos cut,← Nat.add_mul,Nat.sub_add_cancel le]
  | @inner g m n u v a b out model shape inside idx high childEq label price left lm right rm bounds tree fixed parked =>
    have num : delivered s l j = out.length := by unfold delivered;rw [parked.count];omega
    have cut : ¬ count l/2 ≤ j := by omega
    rw [num,childEq] at size
    rw [price,num,if_neg cut,if_neg cut,Nat.mul_one,← same,childEq]
    apply Nat.sub_add_cancel
    rw [JoinAction.slots,Uniform2752.JoinStore.cells,List.length_append]
    exact size.trans (Nat.le_add_right _ _)

theorem CleanHeap.emitted_total (h : CleanHeap l q T f)
    (same : plan.child = h.plan.child) (all : AllSaved plan l q s T f) :
    cost plan.charge (count l-2) + cost (emitted l s) (count l-2) =
      cost h.plan.charge (count l-2) := by
  suffices claim : ∀ n, n ≤ count l-2 → cost plan.charge n + cost (emitted l s) n =
      cost h.plan.charge n from claim _ le_rfl
  intro n
  induction n with
  | zero => intro; rfl
  | succ n ih =>
    intro hi
    have eq := h.emitted_at same (all (n+2) (by omega) (by omega)).state
    have prev := ih (by omega)
    rw [cost,cost,cost]
    omega

#print axioms CleanHeap.emitted_total
end
end Alias29.U2752.JoinSweep
