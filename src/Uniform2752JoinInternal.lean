import Uniform2752JoinReceipt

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

theorem Match.internal (h : Match g T f (JoinWrite.table q) j m n l r)
    (shape : fits T.layer j (.join m n g.cap l r) = true)
    (inner : j < leaves T.layer) (site : LowerSeek.Site b) (pc : s.pc = b)
    (init : Installed (h.job u v k inner) s)
    (state : (h.job u v k inner).atSeek s out)
    (pre : Pre g p k s)
    (left : Produced s g.l m (h.node.left.output u))
    (right : Produced s g.q m (h.node.right.output v))
    (lo : Located g (h.node.left.output u)) (hi : Located g (h.node.right.output v)) :
    ∃ mid t ys blocks cycles,
      Run q s t (g.r-out.length+blocks) ∧ Stable s mid g.a g.cap ∧
      OwnerLoop.Batch q b (matchedIndex b) g p k mid t ys blocks cycles ∧
      g.r+blocks = (slots (h.node.output g.a)).length ∧
      read t (g.f+52) = g.d+4*(h.node.output g.a).batch.length ∧
      JoinPick.Links t g.a (h.node.left.output u) (h.node.right.output v)
        (slots (h.node.output g.a)) ∧
      Returned t g.f g.d k (h.node.output g.a) ∧ out.length ≤ g.r := by
  obtain ⟨mid,path,keep,live,next,data,count,size⟩ := h.finish inner site pc init state
  have al : u%8 = 0 := init.left.aligned
  have ar : v%8 = 0 := init.right.aligned
  have rows : g.m = (values (h.node.left.output u)).length := (h.model u v).align.rows
  have cols : g.n = (values (h.node.right.output v)).length := (h.model u v).align.cols
  have late := pre.later keep
  have x := left.move late lo al (by rw [← rows];exact g.left)
  have y := right.move late hi ar (by rw [← cols];exact g.right)
  have moved := pre.move keep
  have start := moved.input live.ctl count x y lo hi al ar rows cols
  have links : JoinAction.Old g mid (h.node.left.output u) (h.node.right.output v)
      (h.node.output g.a).first := by
    apply JoinPick.Links.old data.links pre.aligned.2
    have len : (h.node.output g.a).first.length = g.r := h.prior.symm
    rw [len]
    have := g.slots.2
    have := g.array.2
    omega
  have head := live.ctl.hd
  rw [TopHash.header,moved.frame,show w g.f+32 = w (g.f+32) from bv_ofNat_add _ _] at head
  obtain ⟨t,ys,blocks,cycles,run,done,total,used,edges,produced⟩ :=
    h.execute shape (.lower site) next start x y lo hi al ar links data.stored head live.ctl.word
  have tail : Run q mid t blocks :=
    run.replay (R := Run q) Run.steps Run.hash Run.trans
  exact ⟨mid,t,ys,blocks,cycles,path.trans tail,keep,done,total,used,edges,
    Returned.ofBatch moved start.start done rfl h.prior.symm total used produced,size⟩

#print axioms Match.internal
end
end Alias29.U2752.JoinNode
