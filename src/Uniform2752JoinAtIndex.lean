import Uniform2752JoinSweep
import Uniform2752JoinAscend
import TopBatchDispatch2752

/-! Relate the local batch layout to the actual allocation indices. -/

namespace Alias29.U2752.JoinSweep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (base lists count count_le list_step list_span capacity seekPC)
open JoinNode (Returned Transfer Parent Pre)
open TopBatch.Next (Layout)
open JoinRecover (Child)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 20000

structure AtIndex (l : Layer) (j : Nat) (g : TopBatch.Next.Layout) : Prop where
  frame : g.f = base j
  slots : g.a = start l j
  out : g.d = buffer l j
  cap : g.cap = capacity l j
  kids : g.kids = base (2*j)
  left : g.l = buffer l (2*j)
  right : g.q = buffer l (2*j+1)

variable {l : Layer} {j p k blocks cycles : Nat} {g : TopBatch.Next.Layout}
  {s t u : MachineState} {q : Hash} {ys : TopBatch.Items} {c : Child}

theorem AtIndex.after (h : AtIndex l j g) (i : Nat) (lt : j < i) (hi : i < count l) :
    g.d+4*g.cap ≤ start l i := by
  rw [h.out,h.cap]
  have := separation lt hi
  omega

theorem AtIndex.completed (h : AtIndex l j g)
    (pre : Pre g p k s) (ports : TopHash.Ports s)
    (keep : JoinPick.Stable s u g.a g.cap)
    (done : OwnerLoop.Batch q (seekPC l) (LowerSeek.matchedIndex (seekPC l)) g p k u t ys blocks cycles)
    (ret : Returned t g.f g.d k c) (pos : c.start = g.a) :
    Move l j s t ∧ Saved l j t k c := by
  have move := Transfer.internal pre ports keep done
  have size := (TopBatch.survivors_length ys).trans done.size
  have eq := ret.used.symm.trans done.used
  have bound : c.batch.length ≤ g.cap := by omega
  rw [h.frame,h.slots,h.out,h.cap] at move
  rw [h.frame,h.out] at ret
  exact ⟨move,ret,pos.trans h.slots,bound.trans_eq h.cap⟩

#print axioms AtIndex.completed
end
end Alias29.U2752.JoinSweep
