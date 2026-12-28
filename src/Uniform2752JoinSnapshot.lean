import Uniform2752JoinRootRun

/-! Data left by a suspended first pass. Only this state appears in
the premises, including the labels, links and partial nonce lists. -/

namespace Alias29.U2752.JoinSweep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinProducer Uniform2752.JoinHeap
open Uniform2752.JoinClean (scan pack)
open Uniform2752.JoinReuse (Pair)
open Uniform2752.JoinPackets (header)
open Uniform2752.Trees (Shape)
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall
open JoinNode (Node Match)
open JoinAction (slots)
open TopBatch.Next (Layout)
open TopBatch (w)
open LowerFrames (count base capacity modulus)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 21000

inductive Snapshot (plan : Plan) (a : Layer) (q : Hash) (initial : MachineState)
    (T : Tree) (f : Tree.Prepare) (j : Nat) : Prop where
  | tip {n : Nat} {x : Word}
      (shape : fits T.layer j (.leaf (capacity a j)) = true)
      (h : Node T f (JoinWrite.table q) j (.leaf (capacity a j)))
      (le : n ≤ capacity a j)
      (childEq : plan.child j = h.output (start a j))
      (label : plan.label j = 1) (price : plan.charge j = (capacity a j-n)*Tip.blocks a)
      (cut : count a/2 ≤ j)
      (frame : Tip.JoinTip.Metadata initial a j n (T.producer j) x)
      (early : x.toNat+72 ≤ base j)
      (triple : Tip.JoinTip.TripleAt initial x (Tip.JoinTip.firstBody f q j n))
      (data : JoinBand.Stored initial (start a j) 1 ((scan T f).read (Tip.JoinTip.table q) j)
        (Tip.JoinTip.entries T f q j n))
  | inner {g : TopBatch.Next.Layout} {m n u v : Nat} {l r : Shape} {out : List Pair}
      (h : Match g T f (JoinWrite.table q) j m n l r)
      (shape : fits T.layer j (.join m n g.cap l r) = true)
      (inside : j < leaves T.layer)
      (idx : AtIndex a j g) (high : 2*j+1 < count a)
      (childEq : plan.child j = h.node.output g.a)
      (label : plan.label j = modulus a (j/2))
      (price : plan.charge j = (JoinAction.slots (h.node.output g.a)).length - out.length)
      (left : plan.child (2*j) = h.node.left.output u) (lm : plan.label (2*j) = m)
      (right : plan.child (2*j+1) = h.node.right.output v) (rm : plan.label (2*j+1) = m)
      (bounds : HT3.Loop.Bounds g (base (j/2)) (modulus a (j/2)))
      (tree : initial.getMem 0x2008 = (T.producer j).tree)
      (fixed : Fixed initial a j (w (header (T.producer j) (pack 0 0))))
      (parked : Parked initial (base j) (h.node.left.output u) (h.node.right.output v)
        m (capacity a j) (start a j) (modulus a (j/2)) (h.node.output g.a).value out)

variable {plan : Plan} {a : Layer} {q : Hash} {initial : MachineState}
  {T : Tree} {f : Tree.Prepare} {j : Nat}

theorem Snapshot.run (h : Snapshot plan a q initial T f j) (layer : T.layer = Tip.JoinTip.layer a)
    (lo : 2 ≤ j) (hi : j < count a) : CanFinish plan a q initial j := by
  cases h with
  | tip shape node le childEq label price cut frame early triple data =>
    exact Tip.JoinTip.from_snapshot layer shape node hi le childEq label price lo cut frame early triple data
  | @inner g m n u v l r out h shape inside idx high childEq label price left lm right rm bounds tree fixed parked =>
    exact h.from_snapshot (out := out) shape inside idx lo high childEq label price
      left lm right rm bounds tree fixed parked

#print axioms Snapshot.run
end
end Alias29.U2752.JoinSweep
