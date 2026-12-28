import Uniform2752JoinCanInner
import Uniform2752JoinParkMove

/-! Internal execution from the suspended batch-entry snapshot.
No premise ranges over intermediate machine states. -/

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

theorem Match.from_snapshot {plan : JoinSweep.Plan} {initial : MachineState}
    (h : Match g T f (JoinWrite.table q) j m n l r)
    (shape : fits T.layer j (.join m n g.cap l r) = true)
    (inner : j < leaves T.layer)
    (idx : AtIndex a j g) (low : 2 ≤ j) (high : 2*j+1 < count a)
    (childEq : plan.child j = h.node.output g.a)
    (label : plan.label j = LowerFrames.modulus a (j/2))
    (price : plan.charge j = (slots (h.node.output g.a)).length - out.length)
    (left : plan.child (2*j) = h.node.left.output u) (lm : plan.label (2*j) = m)
    (right : plan.child (2*j+1) = h.node.right.output v) (rm : plan.label (2*j+1) = m)
    (bounds : HT3.Loop.Bounds g (base (j/2)) (LowerFrames.modulus a (j/2)))
    (tree : initial.getMem 0x2008 = (T.producer j).tree)
    (fixed : JoinSweep.Fixed initial a j
      (w (Uniform2752.JoinPackets.header (T.producer j) (Uniform2752.JoinClean.pack 0 0))))
    (parked : JoinSweep.Parked initial (base j) (h.node.left.output u) (h.node.right.output v)
      m (LowerFrames.capacity a j) (start a j) (LowerFrames.modulus a (j/2))
      (h.node.output g.a).value out) :
    JoinSweep.CanFinish plan a q initial j := by
  refine h.can_finish (p := base (j/2)) (out := out) shape inner idx low high
    childEq label price left lm right rm ?_
  intro t cur
  have hi : j < count a := by omega
  have now := fixed.move cur hi
  have ctl := now.control cur low hi tree
  have st := parked.resume cur hi
  rw [← idx.slots,← idx.cap] at ctl st
  exact ⟨ctl,st,now.parentInput cur low hi idx bounds⟩

#print axioms Match.from_snapshot
end
end Alias29.U2752.JoinNode
