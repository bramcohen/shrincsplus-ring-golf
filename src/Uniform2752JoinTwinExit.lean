import Uniform2752JoinAgain
import Uniform2752JoinCleanPass

/-! A twin flag in the first pass prevents selection, even if an offer
would otherwise be accepted. At full, the machine returns immediately.
On retry, both the flag and the lazy pass survive the callback. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Stores.UpperOffer (regs Snapshot)
open LowerFrames (seekPC)
open TopBatch (read small w)
open JoinSweep (Restored ModeZero AtSeek)
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000

variable {l : Layer} {q : Hash} {s t : MachineState}


open Uniform2752.Digest (Place)
open Stores.UpperOffer.Callback (Veto)
open RingRows (Run)
variable {p : Place}

theorem Again.marked (again : Again q l s t) (veto : Veto s)
    (root : s.getReg .x4 = s.getReg .x6) (base : s.getReg .x6 = 0x92040) :
    Veto t ∧ AtSeek t l 1 := by
  have snap := again.done.snapshot
  have seek : (parent l).seek = seekPC l := by cases l <;> rfl
  have go : t.pc = seekPC l := by rw [again.next.pc,if_pos veto.1,seek]
  have frame : t.getReg .x4 = 0x92040 :=
    (congrArg Snapshot.node snap).trans (root.trans base)
  exact ⟨by unfold Veto;rw [snap];exact veto,go,frame⟩

theorem Batch.marked_full (pc : s.pc = Batch.fullPC l)
    (ctrl : s.getReg .x3 = 0xb2000) (veto : Veto s)
    (env : Environment l s) (q : Hash) (p : Place) :
    ∃ t, Run q s t 0 ∧ End p l s t ∧ t.getReg .x10 = 0 := by
  obtain ⟨t,steps,refused⟩ := OwnerBatch.veto (.lower (LowerFrames.site l)) pc
    veto.1 veto.2 (by rw [ctrl];decide)
  have back : t.pc = (parent l).link := by
    rw [refused.pc,ctrl,env.link]
    cases l <;> rfl
  exact ⟨t,.steps steps,.miss env back refused.zero (refused.regs _ (by decide))
    refused.mem,refused.zero⟩

structure MarkedOffer (l : Layer) (s : MachineState) : Prop where
  ctrl : s.getReg .x3 = 0xb2000
  pc : s.pc = (parent l).base
  veto : Veto s
  root : s.getReg .x4 = s.getReg .x6
  base : s.getReg .x6 = 0x92040
  pair : Stores.UpperOffer.Pair (regs s)

theorem MarkedOffer.stop (z : MarkedOffer l s) (p : Place) : Stop p l s :=
  ⟨z.ctrl,.inr z.pc,fun _ _ => z.pair,fun _ _ good => False.elim (good z.veto)⟩

#print axioms Batch.marked_full
#print axioms Again.marked
#print axioms MarkedOffer.stop
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
