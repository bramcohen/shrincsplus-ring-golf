import Uniform2752JoinTipOutside
import Uniform2752JoinTransfer

/-! Leaf exit with the same descending heap interface as an internal node. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinProducer Uniform2752.JoinHeap Uniform2752.JoinReplay
open Uniform2752.JoinPackets (Body)
open Uniform2752.JoinStore
open JoinNode (Transfer)
open LowerFrames (seekPC)
open TopBatch (w read small)
open TopHash (start)
open RingRows (Run)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

variable {s v t : MachineState} {n cap d j : Nat} {l : Layer}
  {T : Tree} {f : Tree.Prepare} {q : Hash}

theorem Sent.transfer (live : Live T f q l j cap n s) (b : Buffer s cap d)
    (keep : Preserved s v) (last : Live T f q l j cap cap v) (out : Sent l v t cap d)
    (aligned : d%8 = 0) :
    JoinNode.Transfer s t (seekPC l) (s.getReg .x4).toNat (start s).toNat d cap := by
  have reg := out.regs
  have old := keep.regs
  have ports := last.layout.ready
  refine ⟨?_,?_,fun _ => out.mode,(reg _ (by decide)).trans (old _ (by decide)),
    (reg _ (by decide)).trans (old _ (by decide)),
    (reg _ (by decide)).trans (old _ (by decide)),
    ⟨(reg _ (by decide)).trans ports.mode,(reg _ (by decide)).trans ports.src,
      (reg _ (by decide)).trans ports.bytes,(reg _ (by decide)).trans ports.dst,
      (reg _ (by decide)).trans ports.radix⟩,?_,out.outside live b keep last aligned⟩
  · rw [out.pc,keep.base,reg .x6 (by decide)]
    rfl
  · rw [out.cursor,keep.base]
  · have := live.layout.ready.nodeFrame.lo
    have := b.before
    have := b.room
    exact (out.mem 0x2008 (.inl (by rw [keep.base];change 0x2008+8 ≤ _;omega))
      (.inl (by change 0x2008+8 ≤ d;omega))).trans keep.tree

#print axioms Sent.transfer
end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip
