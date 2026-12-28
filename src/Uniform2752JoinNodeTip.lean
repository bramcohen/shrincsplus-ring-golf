import Uniform2752JoinProduce
import Uniform2752JoinChild

/-! Convert the actual lower tip return to the same parent interface
as an internal replay. The tip batch revisits the same list. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinProducer Uniform2752.JoinHeap Uniform2752.JoinReplay
open Uniform2752.JoinPackets (Body)
open Uniform2752.JoinStore
open JoinNode (Node Produced)
open TopHash (start)
open RingRows (Run)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

local instance tipNodeEq : DecidableEq Body := Classical.typeDecidableEq _

private theorem revisit {X : Type} [DecidableEq X] (A : List X) : cells A A = A := by
  have e : A.filter (fun x => decide (x ∉ A)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    obtain ⟨mem,no⟩ := List.mem_filter.mp hx
    exact of_decide_eq_true no mem
  rw [cells,e,List.append_nil]

variable {s : MachineState} {d n cap j : Nat} {q : Hash} {l : Layer}
  {T : Tree} {f : Tree.Prepare}

theorem leaf_eq (h : Node T f (JoinWrite.table q) j (.leaf cap)) (a : Nat) :
    h.output a = child (q := q) a h.unique := by
  unfold JoinNode.Node.output child
  simp only [Rules.run]
  rfl

theorem produce (hl : T.layer = layer l) (shape : fits T.layer j (.leaf cap) = true)
    (h : Node T f (JoinWrite.table q) j (.leaf cap))
    (r : Live T f q l j cap n s) (le : n ≤ cap) (labels : Labels s n) (b : Buffer s cap d) :
    ∃ t, Run q s t ((cap-n)*blocks l) ∧
      (∃ v, Preserved s v ∧ Live T f q l j cap cap v ∧ Sent l v t cap d) ∧
      Produced t d 1 (h.output (start s).toNat) := by
  obtain ⟨t,path,mid,out,data⟩ := handoff (q := q) hl shape h.unique r le labels b
  rw [leaf_eq h]
  refine ⟨t,path,mid,out,?_⟩
  dsimp only [JoinAction.slots,child]
  rw [revisit]
  exact fun i hi => (data i hi).1

#print axioms produce
end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip
