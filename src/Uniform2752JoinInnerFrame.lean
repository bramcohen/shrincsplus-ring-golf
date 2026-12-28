import Uniform2752JoinInnerRun
import Uniform2752JoinRowExit

/-! Unpack a suspended join once. A return from a nested request
can use the new snapshot, since the parent cursor and count have
remained unchanged while the child ran. -/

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
open TopBatch (w read)
open JoinLoop (fieldNat)
open Signer.Scan.RingRows (Run)
open TopSeek (loc field)
open LowerFrames (seekPC count_le count base capacity modulus)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 21000

structure InnerFrame (plan : Plan) (a : Layer) (q : Hash) (s : MachineState)
    (T : Tree) (f : Tree.Prepare) (j : Nat) where
  g : TopBatch.Next.Layout
  m : Nat
  n : Nat
  u : Nat
  v : Nat
  l : Shape
  r : Shape
  out : List Pair
  h : Match g T f (JoinWrite.table q) j m n l r
  shape : fits T.layer j (.join m n g.cap l r) = true
  inner : j < leaves T.layer
  idx : AtIndex a j g
  low : 2 ≤ j
  high : 2*j+1 < count a
  childEq : plan.child j = h.node.output g.a
  label : plan.label j = modulus a (j/2)
  price : plan.charge j = (slots (h.node.output g.a)).length - out.length
  left : plan.child (2*j) = h.node.left.output u
  lm : plan.label (2*j) = m
  right : plan.child (2*j+1) = h.node.right.output v
  rm : plan.label (2*j+1) = m
  bounds : HT3.Loop.Bounds g (base (j/2)) (modulus a (j/2))
  tree : s.getMem 0x2008 = (T.producer j).tree
  fixed : Fixed s a j
      (w (Uniform2752.JoinPackets.header (T.producer j) (Uniform2752.JoinClean.pack 0 0)))
  parked : Parked s (base j) (h.node.left.output u) (h.node.right.output v)
      m (capacity a j) (start a j) (modulus a (j/2))
      (h.node.output g.a).value out

variable {plan : Plan} {a : Layer} {q : Hash} {s t : MachineState}
  {T : Tree} {f : Tree.Prepare} {j cycles : Nat}

theorem unpack_inner (saved : AllSaved plan a q s T f) (low : 2 ≤ j) (high : 2*j+1 < count a) :
    Nonempty (InnerFrame plan a q s T f j) := by
  cases (saved j low (by omega)).state with
  | tip _ _ _ _ _ _ cut _ _ _ _ => omega
  | @inner g m n u v l r out h shape inner idx _ childEq label price left lm right rm bounds tree fixed parked =>
    exact ⟨g,m,n,u,v,l,r,out,h,shape,inner,idx,low,high,childEq,label,price,left,lm,right,rm,
      bounds,tree,fixed,parked⟩

variable (z : InnerFrame plan a q s T f j)

theorem InnerFrame.size : delivered s a j = z.out.length := by
  unfold delivered
  rw [z.parked.count]
  omega

def InnerFrame.Here (t : MachineState) :=
  JoinPick.Have (seekPC a) t
    (JoinPick.test (z.h.node.left.output z.u) (z.h.node.right.output z.v) z.m)
    (z.h.node.left.output z.u).first.length (z.h.node.right.output z.v).first.length
    z.g.cap z.out

theorem InnerFrame.execute (saved : AllSaved plan a q s T f) (cov : Covered s a)
    (mode : ModeZero a s) (free : delivered s a j < capacity a j)
    (steps : Steps Signer.image s cycles cycles t) (keep : TopSeek.Kept s t)
    (frame : t.getReg .x4 = w (base j)) (row : z.Here t)
    (need : Seen s a j (stepAt s j+1)) : Once a q T f j plan s := by
  have hi : j < count a := by have := z.high;omega
  have lo := z.low
  have := count_le a
  have mem (x : Nat) := TopBatch.read_congr keep.mem x
  have patch : Patch a 0 s t := ⟨congrFun keep.mem _,fun x _ _ _ _ => mem x⟩
  have path : Travel a q T f j plan plan s t 0 := Travel.quiet saved cov steps keep
  have flag := path.mode mode
  have step : stepAt t j = stepAt s j := by rw [stepAt,stepAt,mem]
  have len (i : Nat) : delivered t a i = delivered s a i := by rw [delivered,delivered,mem]
  have seen : Seen t a j (fieldNat t 0+1) := by
    rw [← (frame_cursor hi frame).1,step,Seen,len,len]
    exact need
  have fixed := (patch.copy (by omega) hi (by omega)).fixed z.fixed
  have extent := room hi
  unfold buffer at extent
  have parked := z.parked.move (t := t) (by unfold base;omega) (by unfold base;omega)
    (fun x _ _ _ => mem x) (start_align hi) (by omega) (fun x _ _ _ => mem x)
  rw [z.size] at free
  obtain ⟨u,k,run,change,st,exit⟩ := inner_run path.saved z.h z.shape z.inner z.idx lo z.high
    z.childEq z.label z.price z.left z.lm z.right z.rm z.bounds (path.tree.trans z.tree)
    fixed parked frame flag.root flag.mode flag.ports free seen.1 seen.2 row
  exact Once.prepend path (len j) step (finish_row hi frame path.covered seen run change st exit)

#print axioms InnerFrame.execute
end
end Alias29.U2752.JoinSweep
