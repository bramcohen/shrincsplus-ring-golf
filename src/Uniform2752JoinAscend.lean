import Uniform2752JoinParent
import Uniform2752JoinInternal

/-! From a suspended nonroot producer at seek to the ordered output
array for its parent, with the two actual HASH counts added. -/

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

variable {T : Tree} {f : Tree.Prepare} {q : Hash} {j m n k u v p : Nat}
  {l r : Shape} {g : TopBatch.Next.Layout} {s : MachineState} {b : Word} {out : List Pair}

theorem Match.ascend (h : Match g T f (JoinWrite.table q) j m n l r)
    (shape : fits T.layer j (.join m n g.cap l r) = true)
    (inner : j < leaves T.layer) (site : LowerSeek.Site b) (pc : s.pc = b)
    (ctl : JoinPick.Control s g.a g.cap k
      (w (Uniform2752.JoinPackets.header (T.producer j) (Uniform2752.JoinClean.pack 0 0)))
      (T.producer j).tree)
    (state : (h.job u v k inner).atSeek s out)
    (parent : Parent g p k s)
    (left : Returned s g.kids g.l m (h.node.left.output u))
    (right : Returned s (g.kids+64) g.q m (h.node.right.output v))
    (lo : g.d+4*g.cap ≤ u) (hi : g.d+4*g.cap ≤ v) :
    ∃ mid t ys blocks cycles,
      Run q s t (g.r-out.length+blocks) ∧ Stable s mid g.a g.cap ∧
      OwnerLoop.Batch q b (matchedIndex b) g p k mid t ys blocks cycles ∧
      g.r+blocks = (slots (h.node.output g.a)).length ∧
      read t (g.f+52) = g.d+4*(h.node.output g.a).batch.length ∧
      JoinPick.Links t g.a (h.node.left.output u) (h.node.right.output v)
        (slots (h.node.output g.a)) ∧
      Returned t g.f g.d k (h.node.output g.a) ∧ out.length ≤ g.r := by
  obtain ⟨pre,x,y,a,b'⟩ := parent.receive left right lo hi h.rows h.cols
  exact h.internal (u := u) (v := v) (k := k) shape inner site pc ⟨ctl,a,b'⟩ state pre left.produced right.produced x y

#print axioms Match.ascend
end
end Alias29.U2752.JoinNode
