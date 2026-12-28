import Uniform2752JoinOutside
import Uniform2752JoinTipSend

/-! A tip allocation reserves eight bytes per pointer in the frame
installer. Use that boundary when transferring complete dwords. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinProducer Uniform2752.JoinHeap
open Uniform2752.JoinPackets (Body)
open Uniform2752.JoinStore
open JoinNode (Outside)
open TopBatch (w read small)
open TopHash (start)
open RingRows (Run)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

variable {s v t : MachineState} {n cap d j : Nat} {l : Layer}
  {T : Tree} {f : Tree.Prepare} {q : Hash}

theorem Sent.outside (live : Live T f q l j cap n s) (b : Buffer s cap d)
    (keep : Preserved s v) (last : Live T f q l j cap cap v) (out : Sent l v t cap d)
    (aligned : d%8 = 0) :
    JoinNode.Outside s t (s.getReg .x4).toNat (start s).toNat (d+8*cap) := by
  intro z valid lo frame sep
  have addr : (alignToDword (w z)).toNat = z-z%8 := by
    rw [alignToDword_toNat,small (by have := valid.2;omega)]
  have := live.layout.ready.nodeFrame.align
  have := live.count
  have finalCount := last.count
  rw [keep.startEq] at finalCount
  have := b.room
  have := b.aligned
  have := valid.1
  have old : v.getMem (alignToDword (w z)) = s.getMem (alignToDword (w z)) := by
    apply keep.mem
    · omega
    · intro e;rw [e] at addr;omega
    · omega
  have finalMem : t.getMem (alignToDword (w z)) = v.getMem (alignToDword (w z)) := by
    apply out.mem
    · rw [keep.base];omega
    · omega
  rw [TopBatch.read,TopBatch.read,WordMem.getWord32_eq,WordMem.getWord32_eq,finalMem,old]

#print axioms Sent.outside
end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip
