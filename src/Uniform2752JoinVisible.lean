import Uniform2752JoinExposed

/-! Supply a parent's real lazy loads from suspended child frames.
Only the requested prefix is exposed, including when it is empty. -/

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
open JoinPick (body packets packets_eq)
open Uniform2752.JoinState (Frame)
open JoinRecover (Child)
open LowerFrames (count base capacity modulus count_le list_span)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 21000

variable {a : Layer} {s : MachineState} {j m n : Nat} {c : Child}

theorem Exposed.available (h : Exposed s a j m c) (hi : j < count a)
    (need : n ≤ delivered s a j) :
    JoinPick.Available s (w (base j)) c m n := by
  have := count_le a
  have span := heap_span (j := j) (by omega)
  have lo : 0xc0000 ≤ start a j := (list_span hi.le).1
  have space := room hi
  unfold buffer at space
  have bound := h.bound
  refine ⟨span,?_,need.trans h.size,?_,?_,?_,?_⟩
  · rw [TopSeek.first,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),
      ← JoinBand.low s _ span.1,TopBatch.small (by unfold base;omega),h.first,h.slot]
  · rw [h.slot];omega
  · rw [h.slot];omega
  · rw [h.slot];exact start_align hi
  · have cut : (c.first.take (delivered s a j)).take n = c.first.take n := by
      rw [List.take_take,Nat.min_eq_left need]
    rw [← cut]
    intro i lt
    have e := h.data i (by rw [List.length_take] at lt;omega)
    rw [List.getElem_take]
    exact e

theorem Exposed.beyond {i : Nat} (h : Exposed s a j m c) (hi : j < count a)
    (frame : s.getReg .x4 = w (base i)) (lt : i < j) : JoinPick.Beyond s c.start := by
  have := count_le a
  have lo : 0xc0000 ≤ start a j := (list_span hi.le).1
  rw [JoinPick.Beyond,frame,TopBatch.small (by unfold base;omega),h.slot]
  unfold base
  omega

#print axioms Exposed.available
#print axioms Exposed.beyond
end
end Alias29.U2752.JoinSweep
