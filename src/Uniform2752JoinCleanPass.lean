import Uniform2752JoinRestart

/-! From a clean lazy list reaching full, execute the whole lower
batch and callback loop, using the data in the suspended frames. -/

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

variable {T : Tree} {f : Tree.Prepare}

theorem clean_pass (hl : T.layer = Tip.JoinTip.layer l)
    (nodes : ∀ j, 2 ≤ j → j < LowerFrames.count l → JoinSweep.Snapshot plan l q s T f j)
    (pc : s.pc = fullPC l) (zero : s.getReg .x7 = 0) (clean : s.getReg .x26 = 0)
    (last : s.getReg .x28 = w (LowerFrames.base (LowerFrames.count l-1)))
    (root : s.getReg .x6 = 0x92040) (ports : TopHash.Ports s)
    (ctrl : s.getReg .x3 = 0xb2000) (kids : read s (0x92040+16) = 0x92080)
    (env : Environment l s) (p : Place) :
    ∃ u j, Run q s u (JoinSweep.cost plan.charge (LowerFrames.count l-2)+j) ∧
      j ≤ slots s ∧ End p l s u := by
  obtain ⟨v,steps,back⟩ := OwnerBatch.full (.lower (LowerFrames.site l)) pc zero clean
  have tr := restart_transfer back
  have localRun : ∀ j, 2 ≤ j → j < LowerFrames.count l → CanFinish plan l q v j :=
    fun i lo hi => restart_node back ((nodes i lo hi).run hl lo hi)
  obtain ⟨u,j,path,bound,ret⟩ := run_all localRun back.pc (back.frame.trans last)
    back.mode ((back.regs _ (by decide)).trans root) (restart_ports back ports)
    ((back.regs _ (by decide)).trans ctrl) ((TopBatch.read_congr back.mem _).trans kids)
    (tr.env env) p
  have start : Run q s v 0 := .steps steps
  exact ⟨u,j,by simpa only [Nat.zero_add] using start.trans path,
    by rw [← tr.slots_eq];exact bound,ret.pre tr.frame⟩

#print axioms clean_pass
end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch
