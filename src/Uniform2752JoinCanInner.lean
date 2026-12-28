import Uniform2752JoinNodeStep
import Uniform2752JoinDescent

/-! The suffix supplies both child outputs. The remaining premises
concern only the suspended producer and its static heap layout. -/

namespace Alias29.U2752.JoinNode
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinProducer Uniform2752.JoinHeap
open Uniform2752.JoinReuse (Pair)
open Uniform2752.Trees (Shape)
open TopBatch.Next (Layout)
open TopBatch (w read)
open JoinAction (Located slots values)
open JoinPick (Installed Stable)
open Signer.Scan.RingRows (Run)
open LowerSeek (matchedIndex)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 26000

open Signer.Scan.Attached (Layer)
open LowerFrames (base count seekPC)
open JoinSweep (start buffer AtIndex Saved Move)

variable {a : Layer} {T : Tree} {f : Tree.Prepare} {q : Hash} {j m n k u v p : Nat}
  {l r : Shape} {g : TopBatch.Next.Layout} {s : MachineState} {b : Word} {out : List Pair}

theorem Match.can_finish {plan : JoinSweep.Plan} {initial : MachineState}
    (h : Match g T f (JoinWrite.table q) j m n l r)
    (shape : fits T.layer j (.join m n g.cap l r) = true)
    (inner : j < leaves T.layer)
    (idx : AtIndex a j g) (low : 2 ≤ j) (high : 2*j+1 < count a)
    (childEq : plan.child j = h.node.output g.a)
    (label : plan.label j = k)
    (price : plan.charge j = (slots (h.node.output g.a)).length - out.length)
    (left : plan.child (2*j) = h.node.left.output u) (lm : plan.label (2*j) = m)
    (right : plan.child (2*j+1) = h.node.right.output v) (rm : plan.label (2*j+1) = m)
    (setup : ∀ s, JoinSweep.Cursor a initial j s →
      JoinPick.Control s g.a g.cap k
        (w (Uniform2752.JoinPackets.header (T.producer j) (Uniform2752.JoinClean.pack 0 0)))
        (T.producer j).tree ∧
      (h.job u v k inner).atSeek s out ∧ Parent g p k s) :
    JoinSweep.CanFinish plan a q initial j := by
  intro s cur suffix
  have pc : s.pc = seekPC a := by rw [cur.pc,JoinSweep.entry,if_neg (by omega)]
  have x := suffix (2*j) (by omega) (by omega)
  have y := suffix (2*j+1) (by omega) high
  rw [left,lm] at x
  rw [right,rm] at y
  obtain ⟨ctl,state,parent⟩ := setup s cur
  obtain ⟨t,blocks,run,move,saved,edges,total⟩ :=
    h.step shape inner pc idx low high ctl state parent x y
  have eq : plan.charge j = blocks := by omega
  refine ⟨t,by rw [eq];exact run,move,?_,?_⟩
  · rw [childEq,label];exact saved
  · intro _
    rw [childEq,left,right]
    exact edges

#print axioms Match.can_finish
end
end Alias29.U2752.JoinNode
