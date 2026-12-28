import Uniform2752JoinProduce
import SignRouteBatchBridge

/-! At the final lower child, restrict the root path obligation to the
actual ordered output addresses. The budget for forming that list is
exactly the number of new slots, excluding reused pointers. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinProducer Uniform2752.JoinHeap
open Uniform2752.JoinPackets (Body)
open Uniform2752.JoinClean (pack)
open Uniform2752.Trees (Shape)
open Uniform2752.Digest (Place)
open JoinNode (Match Produced)
open JoinAction (Old Located)
open JoinBand (Stored)
open TopBatch (w Output survivors)
open RingRows (Run)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 22000

local instance rootEq : DecidableEq Body := Classical.typeDecidableEq _

variable {s t : MachineState} {d : Nat} {xs ys : List Nat}

private theorem output_eq (l : TopBatch.Output t d xs) (r : TopBatch.Output t d ys) (len : xs.length = ys.length) :
    xs = ys := by
  induction xs generalizing d ys with
  | nil => exact (List.eq_nil_of_length_eq_zero len.symm).symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      exact congrArg₂ List.cons (l.1.symm.trans r.1)
        (ih l.2 r.2 (Nat.succ.inj len))

def pointers (c : JoinRecover.Child) :=
  Uniform2752.JoinBatch.addresses c.start c.first c.batch

variable {l : Layer} {g : HT3.Loop.Layout} {k a u v m n : Nat} {p : Place}
  {T : Tree} {f : Tree.Prepare} {q : Hash} {L R : Shape}

theorem Staged.ordered (stage : Staged l g k a xs s)
    (h : Match g T f (JoinWrite.table q) 2 m n L R)
    (shape : fits T.layer 2 (.join m n g.cap L R) = true)
    (left : Produced s g.l m (h.node.left.output u))
    (right : Produced s g.q m (h.node.right.output v))
    (lo : Located g (h.node.left.output u)) (hi : Located g (h.node.right.output v))
    (al : u%8 = 0) (ar : v%8 = 0)
    (old : Old g s (h.node.left.output u) (h.node.right.output v) (h.node.output g.a).first)
    (prior : Stored s g.a k (h.node.output g.a).value (h.node.output g.a).first)
    (head : s.getMem (w (g.f+32)) = w (Uniform2752.JoinPackets.header (T.producer 2) (Uniform2752.JoinClean.pack 0 0)))
    (tree : s.getMem 0x2008 = (T.producer 2).tree) :
    ∃ t vs b c, Run q s t b ∧ Last q l g k s t vs b c ∧
      g.r+b = (JoinAction.slots (h.node.output g.a)).length ∧
      Produced t g.d k (h.node.output g.a) ∧
      survivors vs = pointers (h.node.output g.a) := by
  obtain ⟨t,vs,b,c,path,out,count,used,_,produced⟩ :=
    h.execute shape (.lower (LowerFrames.site l)) stage.pc stage.input
      left right lo hi al ar old prior head tree
  have run : Run q s t b :=
    path.replay (R := Run q) Run.steps Run.hash Run.trans
  refine ⟨t,vs,b,c,run,out,count,produced,output_eq out.output produced.output.data ?_⟩
  rw [out.used] at used
  simp only [pointers,Uniform2752.JoinBatch.addresses,Uniform2752.JoinStore.refs,List.length_map]
  omega

theorem ordered_return {child : JoinRecover.Child} {vs : TopBatch.Items} {b c : Nat}
    (stage : Staged l g k a xs s) (path : Run q s t b) (out : Last q l g k s t vs b c)
    (eq : survivors vs = pointers child) (paths : Paths p l t (pointers child) xs)
    (env : Environment l s) :
    ∃ u j, Run q s u (b+j) ∧ j ≤ slots s ∧ End p l s u := by
  have tr := stage.transfer path out
  have grid : Grid p l t := stage.grid out (by rw [eq];exact paths)
  obtain ⟨u,j,next,bound,ret⟩ := run q grid (stage.started out) (tr.env env)
  exact ⟨u,j,path.trans next,by rw [← tr.slots_eq];exact bound,ret.pre tr.frame⟩

#print axioms Staged.ordered
#print axioms ordered_return
end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch
