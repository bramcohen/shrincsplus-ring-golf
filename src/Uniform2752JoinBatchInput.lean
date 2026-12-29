import Uniform2752JoinBatchRecovery
import Uniform2752JoinAllocation

/-! Bind the installed owner loop to the two filtered arrays and to
the actual number of slots used before the loop. -/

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

theorem output_mem {d : Nat} (h : TopBatch.Output s d xs) (lt : i < xs.length) :
    read s (d+4*i) ∈ xs := by
  induction xs generalizing d i with
  | nil => simp at lt
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := h
    cases i with
    | zero => simp [head]
    | succ i =>
      rw [show d+4*(i+1) = d+4+4*i by omega]
      exact List.mem_cons_of_mem _ (ih tail (by simpa using lt))

structure Sources (l : Layer) (i : Nat) (s : MachineState) (g : TopBatch.Next.Layout) : Prop where
  left : ∀ x < g.m, Point l (delivered s l) (2*i) (w (read s (g.row x)))
  right : ∀ y < g.n, Point l (delivered s l) (2*i+1) (w (read s (g.col y)))

theorem Active.input (h : Active l i init s nx ny) :
    ∃ g : TopBatch.Next.Layout, AtIndex l i g ∧ g.r = delivered s l i ∧ Sources l i s g ∧
      HT3.Loop.Input g (base (i/2)) (modulus l (i/2)) s := by
  have lo := h.lo
  have kids := h.kids
  have hi : i < count l := by omega
  obtain ⟨xs,left⟩ := h.left
  obtain ⟨ys,right⟩ := h.right
  obtain ⟨g,idx,r,m,n,bounds⟩ := allocation lo kids h.row.size left.size right.size
  have src : Sources l i s g := by
    constructor
    · intro x hx
      rw [Layout.row,idx.left]
      exact left.ptr _ (output_mem left.data (by omega))
    · intro y hy
      rw [Layout.col,idx.right]
      exact right.ptr _ (output_mem right.data (by omega))
  have row := h.row.fixed (by omega)
  have ne : s.getReg .x4 ≠ s.getReg .x6 := by
    intro eq
    have pos := h.focus.address hi
    rw [eq,h.focus.root] at pos
    change 0x92040 = base i at pos
    unfold base at pos
    omega
  have span (j : Nat) (low : 2 ≤ j) (high : j < count l) (x : Word)
      (slot : Point l (delivered s l) j x) : TopHash.Span x 32 := by
    obtain ⟨a,b,c⟩ := slot.entry high (h.graph.bound _ low high)
    exact ⟨by omega,by change x.toNat + 32 ≤ 2^24;omega,by omega⟩
  refine ⟨g,idx,r,src,bounds,by rw [idx.frame];exact h.focus.frame,ne,
    by rw [h.mode];decide,h.focus.ports,by rw [idx.cap];exact LowerFrames.cap_pos lo hi,
    ?_,?_,?_,?_,row.label,?_,?_,?_,?_,?_,?_,?_,
    fun x hx => span _ (by omega) (by omega) _ (src.left x hx),
    fun y hy => span _ (by omega) kids _ (src.right y hy)⟩
  · rw [idx.frame,idx.slots];exact row.first
  · rw [idx.frame,idx.slots,r];exact h.row.last
  · rw [idx.frame,idx.kids];exact row.kids
  · rw [idx.frame];exact row.parent
  · rw [idx.frame,idx.out];exact row.out
  · rw [idx.frame,idx.out];exact row.used
  · rw [idx.frame,idx.out,idx.cap];exact row.stop
  · rw [idx.kids,idx.left];exact left.lower
  · rw [idx.kids,Layout.row,idx.left,m];exact left.upper
  · rw [idx.kids,idx.right,show base (2*i)+112 = base (2*i+1)+48 by unfold base;omega]
    exact right.lower
  · rw [idx.kids,Layout.col,idx.right,n,show base (2*i)+116 = base (2*i+1)+52 by unfold base;omega]
    exact right.upper

#print axioms Active.input
end
end Alias29.U2752.JoinSweep.Physical
