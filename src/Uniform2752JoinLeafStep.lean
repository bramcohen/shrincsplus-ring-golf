import Uniform2752JoinTipTransfer
import Uniform2752JoinNodeTip
import Uniform2752JoinSweep

/-! A leaf step at the physical list arena reserved by the installer. -/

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

theorem leaf_step (hl : T.layer = layer l)
    (shape : fits T.layer j (.leaf (capacity l j)) = true)
    (h : Node T f (JoinWrite.table q) j (.leaf (capacity l j)))
    (r : Live T f q l j (capacity l j) n s) (le : n ≤ capacity l j) (labels : Labels s n)
    (b : Buffer s (capacity l j) (buffer l j))
    (frame : (s.getReg .x4).toNat = LowerFrames.base j)
    (pos : (start s).toNat = JoinSweep.start l j) :
    ∃ t, Run q s t ((capacity l j-n)*blocks l) ∧ Move l j s t ∧
      JoinSweep.Saved l j t 1 (h.output (JoinSweep.start l j)) := by
  obtain ⟨t,path,⟨v,keep,last,out⟩,done⟩ := leaf_returned hl shape h r le labels b
  have al : buffer l j%8 = 0 := by
    unfold buffer
    rw [← pos]
    have := b.aligned
    omega
  have step := out.transfer r b keep last al
  rw [frame,pos] at done step
  refine ⟨t,path,step,done,rfl,?_⟩
  rw [leaf_eq h]
  dsimp only [child]
  simp only [entries,List.length_map,List.length_range,le_refl]

#print axioms leaf_step
end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip
