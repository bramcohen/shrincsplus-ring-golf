import Uniform2752JoinBatchInput
import Uniform2752JoinUse

/-! Both operand arrays stay readable at their original addresses
through all comparisons and insertions. -/

namespace Alias29.U2752.JoinSweep.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (base addr lists count count_le list_span capacity modulus Fields)
open TopBatch (w read small)
open Uniform2752.JoinHeap Uniform2752.JoinProducer
open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (layer)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 19000


variable {l : Layer} {s t : MachineState} {j i n : Nat}

open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (Focus AnyAdded)
open JoinPick (changes)

open Signer.Scan.Attached.Route.LowerCall.Physical (Graph Point bump)
open Signer.Scan.Attached.Route.LowerCall.Tip (blocks)
open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (Same step_any)
open LowerFrames (seekPC)
open Signer.Scan.RingRows (Run)
open TopSeek (loc)

open Signer.Scan.Attached.Route.LowerCall (Again)
open JoinBand (Band)
open JoinLoop (Updated fieldNat)
variable {q : Hash} {u : MachineState} {m a p : Nat}

open Signer.Scan.Attached.Route.LowerCall.Batch (Listed Grid)
open Uniform2752.Digest (Place)
variable {init : MachineState} {xs ys : List Nat}

open JoinPick (Completed RawCursor)
open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (read_word)
open Uniform2752.JoinPartner (width)
variable {nx ny : Nat}
open TopBatch.Next (Layout)
variable {g : TopBatch.Next.Layout}
open Signer.Scan.Lower (children)
open TopBatch (Items)
open TopSeek (loc)
open HT3.Loop (Bounds refresh)
variable {orig : MachineState} {ps ts : Items} {b : Word} {r x y k : Nat}

structure Wired (l : Layer) (i : Nat) (orig s : MachineState) (g : TopBatch.Next.Layout) : Prop where
  lo : 2 ≤ i
  kids : 2*i+1 < count l
  idx : AtIndex l i g
  graph : Graph l (delivered orig l) orig
  src : Sources l i orig g
  later : JoinAction.Later g orig s

theorem Wired.setup (lo : 2 ≤ i) (kids : 2*i+1 < count l) (idx : AtIndex l i g)
    (graph : Graph l (delivered s l) s) (src : Sources l i s g)
    (mem : t.mem = (TopBatch.completed s g.f).mem) : Wired l i s t g := by
  have := g.frame.2.2
  have := g.children.2
  have := g.slots.2
  refine ⟨lo,kids,idx,graph,src,?_⟩
  intro z low ok
  exact (TopBatch.read_congr mem _).trans (HT3.Loop.complete g s z ok (by omega))

theorem Wired.move (h : Wired l i orig s g) (next : JoinAction.Later g s t) :
    Wired l i orig t g :=
  ⟨h.lo,h.kids,h.idx,h.graph,h.src,fun z lo ok => (next z lo ok).trans (h.later z lo ok)⟩

theorem Wired.pair (h : Wired l i orig s g) (hx : x < g.m) (hy : y < g.n)
    (left : t.getReg .x17 = w (read s (g.row x)))
    (right : t.getReg .x18 = w (read s (g.col y))) :
    Point l (delivered orig l) (2*i) (t.getReg .x17) ∧
    Point l (delivered orig l) (2*i+1) (t.getReg .x18) := by
  obtain ⟨al,lo,hi⟩ := g.left
  obtain ⟨ar,lr,hr⟩ := g.right
  rw [left,right,h.later (g.row x) (by unfold TopBatch.Next.Layout.row;omega)
    (by unfold TopBatch.Next.Layout.row;constructor <;> omega),
    h.later (g.col y) (by unfold TopBatch.Next.Layout.col;omega)
    (by unfold TopBatch.Next.Layout.col;constructor <;> omega)]
  exact ⟨h.src.left x hx,h.src.right y hy⟩

#print axioms Wired.pair
end
end Alias29.U2752.JoinSweep.Physical
