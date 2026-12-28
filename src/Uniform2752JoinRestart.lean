import Uniform2752JoinSnapshot
import OwnerBatchEntry2752

/-! The five instructions from a clean full first-pass frame to the
last producer leave every suspended snapshot readable. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (w small read)
open JoinSweep (Cursor Suffix Plan)
open RingRows (Run)
open JoinSweep (buffer cost CanFinish)
open LowerFrames (seekPC)
open OwnerBatch (Restarted)
open Uniform2752.JoinProducer (Tree)
open Uniform2752.Digest (Place)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000

variable {s t : MachineState} {l : Layer} {plan : Plan} {p : Place}

variable {q : Hash}

variable {u : MachineState} {b : Word} {j : Nat}

theorem restart_transfer (back : Restarted b s t) : Transfer s t :=
  ⟨back.regs _ (by decide),congrFun back.mem _,congrFun back.mem _,fun x _ => congrFun back.mem x⟩

theorem restart_cursor (back : Restarted b s t) (cur : Cursor l t j u) :
    Cursor l s j u :=
  ⟨cur.pc,cur.frame,cur.mode,cur.root,cur.control.trans (back.regs _ (by decide)),
    cur.stack.trans (back.regs _ (by decide)),
    fun z v ok => (cur.kept z v ok).trans (TopBatch.read_congr back.mem z),
    cur.ports,cur.tree.trans (congrFun back.mem _),
    fun z lo hi v => (cur.frames z lo hi v).trans (TopBatch.read_congr back.mem z),
    fun z lo hi v => (cur.slots z lo hi v).trans (TopBatch.read_congr back.mem z)⟩

theorem restart_ports (back : Restarted b s t) (h : TopHash.Ports s) : TopHash.Ports t :=
  ⟨(back.regs _ (by decide)).trans h.mode,(back.regs _ (by decide)).trans h.src,
    (back.regs _ (by decide)).trans h.bytes,(back.regs _ (by decide)).trans h.dst,
    (back.regs _ (by decide)).trans h.radix⟩

theorem restart_node (back : Restarted b s t) (node : CanFinish plan l q s j) :
    CanFinish plan l q t j :=
  fun u cur suffix => node u (restart_cursor back cur) suffix

#print axioms restart_node
end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch
