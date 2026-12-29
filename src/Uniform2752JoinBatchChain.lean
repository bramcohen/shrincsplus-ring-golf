import Uniform2752JoinBatchInput
import Uniform2752JoinUse

/-! Track the child links in the record area separately from the
output list. Reuse extends only the list. A fresh insertion extends
both the list and the record area. -/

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

def Edges (l : Layer) (i : Nat) (orig s : MachineState) (g : TopBatch.Next.Layout) (n : Nat) :=
  ∀ k < n, let pair := children s (w (g.a+32*k))
    Point l (delivered orig l) (2*i) pair.1 ∧ Point l (delivered orig l) (2*i+1) pair.2

structure Chain (l : Layer) (i : Nat) (orig s : MachineState) (g : TopBatch.Next.Layout)
    (n : Nat) (ps : Items) : Prop where
  low : g.r ≤ n
  room : g.a+32*n ≤ g.d
  edges : Edges l i orig s g n
  ptr : ∀ z ∈ ps.map Prod.fst, ∃ j < n, z = g.a+32*j

theorem Edges.move (e : Edges l i orig s g n) (fit : g.a+32*n ≤ g.d)
    (al : g.a%8 = 0) (band : Band s t g.a g.d) : Edges l i orig t g n := by
  intro j lt
  have := g.array.2
  have pos : (w (g.a+32*j)+16).toNat = g.a+32*j+16 := by
    rw [show w (g.a+32*j)+16 = w (g.a+32*j+16) from bv_ofNat_add _ _,small (by omega)]
  have eq := band.word (by omega) (w (g.a+32*j)+16) (by omega) (by omega) (by omega)
  simp only [children,eq]
  exact e j lt

theorem Chain.move (h : Chain l i orig s g n ps) (al : g.a%8 = 0)
    (band : Band s t g.a g.d) : Chain l i orig t g n ps :=
  ⟨h.low,h.room,h.edges.move h.room al band,h.ptr⟩

theorem Chain.turn (h : Chain l i orig s g n ps) (al : g.a%8 = 0)
    (f : TopBatch.Next.Frame g s t) : Chain l i orig t g n ps := by
  have := g.frame.2.2
  have := g.children.2
  exact h.move al (fun z lo hi ok => f z ok (by omega) (.inl (by omega)))

theorem Chain.reuse (h : Chain l i orig s g n ps) (old : k < g.r) (t : MachineState) :
    Chain l i orig s g n (TopBatch.Next.extend g t ps k) := by
  refine ⟨h.low,h.room,h.edges,?_⟩
  intro z hz
  simp only [TopBatch.Next.extend,TopBatch.singleton,List.map_append,List.map_cons,List.map_nil,
    List.mem_append,List.mem_singleton] at hz
  exact hz.elim (h.ptr z) (fun eq => ⟨k,old.trans_le h.low,eq⟩)

theorem Chain.setup (idx : AtIndex l i g) (lo : 2 ≤ i) (kids : 2*i+1 < count l)
    (prior : g.r = delivered s l i) (graph : Graph l (delivered s l) s)
    (mem : t.mem = (TopBatch.completed s g.f).mem) : Chain l i s t g g.r [] := by
  have := g.frame.2.2
  have := g.children.2
  have e : Edges l i s s g g.r := by
    intro j lt
    exact graph.edges i lo kids _ ⟨j,by omega,by rw [idx.slots]⟩
  refine ⟨le_rfl,g.slots.2,e.move g.slots.2 (by rw [idx.slots];exact start_align (by omega)) ?_,
    by simp⟩
  intro z low _ ok
  exact (TopBatch.read_congr mem _).trans (HT3.Loop.complete g s z ok (by omega))

#print axioms Chain.setup
#print axioms Chain.reuse
end
end Alias29.U2752.JoinSweep.Physical
