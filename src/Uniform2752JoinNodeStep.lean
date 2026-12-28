import Uniform2752JoinAtIndex

/-! One internal return from the two entries already present in the suffix. -/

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

theorem Match.step (h : Match g T f (JoinWrite.table q) j m n l r)
    (shape : fits T.layer j (.join m n g.cap l r) = true)
    (inner : j < leaves T.layer) (pc : s.pc = seekPC a)
    (idx : AtIndex a j g) (low : 2 ≤ j) (high : 2*j+1 < count a)
    (ctl : JoinPick.Control s g.a g.cap k
      (w (Uniform2752.JoinPackets.header (T.producer j) (Uniform2752.JoinClean.pack 0 0)))
      (T.producer j).tree)
    (state : (h.job u v k inner).atSeek s out)
    (parent : Parent g p k s)
    (left : Saved a (2*j) s m (h.node.left.output u))
    (right : Saved a (2*j+1) s m (h.node.right.output v)) :
    ∃ t blocks, Run q s t blocks ∧ Move a j s t ∧ Saved a j t k (h.node.output g.a) ∧
      JoinPick.Links t g.a (h.node.left.output u) (h.node.right.output v)
        (slots (h.node.output g.a)) ∧
      out.length + blocks = (slots (h.node.output g.a)).length := by
  have x : Returned s g.kids g.l m (h.node.left.output u) := by
    rw [idx.kids,idx.left];exact left.result
  have y : Returned s (g.kids+64) g.q m (h.node.right.output v) := by
    rw [idx.kids,idx.right,show base (2*j)+64 = base (2*j+1) by unfold base;omega]
    exact right.result
  have lo : g.d+4*g.cap ≤ u := by
    have pos : u = start a (2*j) := left.position
    rw [pos];exact idx.after _ (by omega) (by omega)
  have hi : g.d+4*g.cap ≤ v := by
    have pos : v = start a (2*j+1) := right.position
    rw [pos];exact idx.after _ (by omega) high
  obtain ⟨pre,locL,locR,resL,resR⟩ := parent.receive x y lo hi h.rows h.cols
  obtain ⟨mid,t,ys,blocks,cycles,path,stable,done,total,_,edges,ret,len⟩ :=
    h.internal (u := u) (v := v) (k := k) shape inner (LowerFrames.site a) pc
      ⟨ctl,resL,resR⟩ state pre x.produced y.produced locL locR
  obtain ⟨move,saved⟩ := idx.completed pre ctl.ports stable done ret rfl
  exact ⟨t,_,path,move,saved,edges,by omega⟩

#print axioms Match.step
end
end Alias29.U2752.JoinNode
