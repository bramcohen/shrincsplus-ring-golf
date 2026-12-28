import Uniform2752JoinReturned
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

private theorem stored_tip {t : MachineState} {a : Nat}
    {A : List Body} {value : Body → Uniform2752.JoinClean.Value}
    (data : Values t a value A) (aligned : a%8 = 0) (room : a+32*A.length ≤ 2^24)
    (labels : ∀ i (hi : i < A.length),
      TopBatch.read t (a+32*i+24) = (value A[i]).val % 2^120 % 1) :
    JoinBand.Stored t a 1 value A := by
  intro i hi
  refine ⟨(data i hi).1,?_,(data i hi).2⟩
  let p := TopBatch.w (a+32*i)+24
  have pos : p.toNat = a+32*i+24 := by
    have e : (TopBatch.w (a+32*i)).toNat = a+32*i := TopBatch.small (by omega)
    unfold p
    rw [BitVec.toNat_add_of_lt (by change (TopBatch.w (a+32*i)).toNat+24 < 2^64;omega),e]
    rfl
  have label := labels i hi
  rw [← pos,JoinBand.low t p (by omega)] at label
  exact label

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
  refine stored_tip data b.aligned ?_ ?_
  · have := b.room
    have := b.limit
    rw [entries,List.length_map,List.length_range]
    omega
  · have read := out.labels
    dsimp only [JoinAction.slots,child] at read
    rw [revisit] at read
    exact read

theorem leaf_returned (hl : T.layer = layer l) (shape : fits T.layer j (.leaf cap) = true)
    (h : Node T f (JoinWrite.table q) j (.leaf cap))
    (r : Live T f q l j cap n s) (le : n ≤ cap) (labels : Labels s n) (b : Buffer s cap d) :
    ∃ t, Run q s t ((cap-n)*blocks l) ∧
      (∃ v, Preserved s v ∧ Live T f q l j cap cap v ∧ Sent l v t cap d) ∧
      JoinNode.Returned t (s.getReg .x4).toNat d 1 (h.output (start s).toNat) := by
  obtain ⟨t,path,⟨v,keep,last,out⟩,ok⟩ := produce hl shape h r le labels b
  refine ⟨t,path,⟨v,keep,last,out⟩,ok,?_,?_,?_,?_,?_,?_⟩
  all_goals try rw [leaf_eq h]
  · rw [← keep.base,← keep.startEq];exact out.startEq
  · dsimp only [child]
    rw [entries,List.length_map,List.length_range,← keep.base,← keep.startEq]
    exact out.complete
  · rw [← keep.base];exact out.outEq
  · dsimp only [child]
    rw [entries,List.length_map,List.length_range,← keep.base]
    exact out.used
  · exact b.aligned
  · dsimp only [JoinAction.slots,child]
    rw [revisit,entries,List.length_map,List.length_range]
    exact b.room

#print axioms leaf_returned
#print axioms produce
end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip
