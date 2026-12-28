import Uniform2752JoinLeafStep
import Uniform2752JoinDescent

/-! A tip consumes the remaining nonces from its suspended prefix. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinProducer Uniform2752.JoinHeap Uniform2752.JoinReplay
open Uniform2752.JoinPackets (Body)
open Uniform2752.JoinStore
open JoinNode (Node)
open JoinSweep (Saved Move buffer)
open LowerFrames (capacity)
open LowerFrames (seekPC)
open TopBatch (w read small)
open TopHash (start)
open RingRows (Run)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

variable {s : MachineState} {n j : Nat} {l : Layer} {T : Tree} {f : Tree.Prepare} {q : Hash}

theorem can_finish {plan : JoinSweep.Plan} {initial : MachineState}
    (hl : T.layer = layer l) (shape : fits T.layer j (.leaf (capacity l j)) = true)
    (h : Node T f (JoinWrite.table q) j (.leaf (capacity l j)))
    (cut : LowerFrames.count l/2 ≤ j) (hi : j < LowerFrames.count l) (le : n ≤ capacity l j)
    (childEq : plan.child j = h.output (JoinSweep.start l j))
    (label : plan.label j = 1) (price : plan.charge j = (capacity l j-n)*blocks l)
    (setup : ∀ s, JoinSweep.Cursor l initial j s →
      Live T f q l j (capacity l j) n s ∧ Labels s n ∧
      Buffer s (capacity l j) (buffer l j) ∧ (start s).toNat = JoinSweep.start l j) :
    JoinSweep.CanFinish plan l q initial j := by
  intro s cur _
  obtain ⟨live,labels,b,pos⟩ := setup s cur
  have := LowerFrames.count_le l
  have frame : (s.getReg .x4).toNat = LowerFrames.base j := by
    rw [cur.frame,small (by unfold LowerFrames.base;omega)]
  obtain ⟨t,path,move,saved⟩ := leaf_step hl shape h live le labels b frame pos
  refine ⟨t,by rw [price];exact path,move,?_,?_⟩
  · rw [childEq,label];exact saved
  · intro inner;omega

#print axioms can_finish
end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip
