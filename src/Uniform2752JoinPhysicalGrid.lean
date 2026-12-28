import Uniform2752JoinPhysical
import Uniform2752JoinAgain

/-! The same graph supplies the lazy callback and the batch root grid.
The graph survives the offer scratch writes on a retry. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Place)
open Uniform2752.JoinProducer (Tree)
open JoinSweep (Issued AllSaved Covered Plan)
open Stores.UpperOffer (Entry)
open LowerFrames (seekPC)
open TopSeek (loc)
open LowerSeek (matchedIndex)
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000


open JoinSweep (start start_align buffer room)
open LowerFrames (capacity)
open TopBatch (w small)
variable {l : Layer} {s t : MachineState} {j : Nat} {x y : Word} {n r : Nat → Nat}


variable {q : Hash} {a b : Nat} {xs ys : List Nat}

theorem Graph.retry (g : Graph l n s) (back : Again q l s t) : Graph l n t :=
  g.move (fun _ lo => back.producers (.inr (by omega)))

theorem Graph.grid (g : Graph l n s) (p : Place)
    (kids : TopCombine.read s (0x92040+16) = 0x92080)
    (left : Batch.Listed s a xs) (right : Batch.Listed s b ys)
    (lo : Batch.left s = w a) (hi : Batch.leftEnd s = w (a+4*xs.length))
    (start : Batch.right s = w b) (stop : Batch.rightEnd s = w (b+4*ys.length))
    (ix : ∀ v ∈ xs, Point l n 2 (w v)) (iy : ∀ v ∈ ys, Point l n 3 (w v)) :
    Batch.Grid p l s := by
  constructor
  · exact kids
  · rw [lo,hi];exact left.range
  · rw [start,stop];exact right.range
  · rw [lo,hi]
    intro z live
    obtain ⟨v,h,eq⟩ := left.ptr live
    rw [eq];exact left.entry _ h
  · rw [start,stop]
    intro z live
    obtain ⟨v,h,eq⟩ := right.ptr live
    rw [eq];exact right.entry _ h
  · rw [lo,hi,start,stop]
    intro z u live live'
    obtain ⟨v,h,eq⟩ := left.ptr live
    obtain ⟨r,k,eq'⟩ := right.ptr live'
    rw [eq,eq']
    exact g.links p (ix v h) (iy r k)

#print axioms Graph.grid
#print axioms Graph.retry
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Physical
