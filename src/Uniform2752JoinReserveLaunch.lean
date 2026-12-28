import Uniform2752JoinReserveBatch

/-! Restart at the final nonroot frame. The jump resets registers
only, so the physical budget carries through without a new allowance. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (w small read)
open JoinSweep (Cursor Suffix Plan)
open RingRows (Run)
open JoinSweep (buffer cost CanFinish)
open LowerFrames (seekPC)
open Uniform2752.Digest (Place)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000

variable {s t : MachineState} {l : Layer} {plan : Plan} {p : Place}

variable {q : Hash}


open JoinSweep.Physical (reserve residual)
variable {init : MachineState} {I : Nat → MachineState → Prop} {j : Nat}


theorem LocalRecovery.launch (walk : LocalRecovery q l s I)
    (pc : s.pc = fullPC l) (zero : s.getReg .x7 = 0) (clear : s.getReg .x26 = 0)
    (last : s.getReg .x28 = w (LowerFrames.base (LowerFrames.count l-1)))
    (root : s.getReg .x6 = 0x92040) (ports : TopHash.Ports s)
    (ctrl : s.getReg .x3 = 0xb2000) (env : Environment l s)
    (live : ∀ u, OwnerBatch.Restarted (seekPC l) s u → I (LowerFrames.count l-1) u)
    (grid : ∀ t, Cursor l s 1 t → I 1 t → Grid p l t) :
    ∃ t k, Run q s t k ∧ k ≤ reserve l s + slots s ∧ End p l s t := by
  obtain ⟨u,steps,back⟩ := OwnerBatch.full (.lower (LowerFrames.site l)) pc zero clear
  have tr := restart_transfer back
  have eq : residual l u = residual l s := by
    funext i
    unfold JoinSweep.Physical.residual JoinSweep.delivered
    rw [TopBatch.read_congr back.mem]
  have resumed : LocalRecovery q l u I := by
    intro i lo hi v cur inv
    rw [eq]
    exact walk i lo hi v (restart_cursor back cur) inv
  obtain ⟨t,k,path,bound,done⟩ := resumed.run (live u back) back.pc
    (back.frame.trans last) back.mode ((back.regs _ (by decide)).trans root)
    (restart_ports back ports) ((back.regs _ (by decide)).trans ctrl) (tr.env env)
    (fun t cur inv => grid t (restart_cursor back cur) inv)
  rw [reserve,eq,tr.slots_eq] at bound
  have first : Run q s u 0 := .steps steps
  exact ⟨t,_,first.trans path,by rw [Nat.zero_add];exact bound,done.pre tr.frame⟩

#print axioms LocalRecovery.launch
end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch
