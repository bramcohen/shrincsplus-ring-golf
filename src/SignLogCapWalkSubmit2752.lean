import SignLogOwnerEnter2752
import SignLogOwnerBack2752
import SignLogCapWalkSteps2752

/-! The positive debit, packet and actual one-block reply.
See LogCapOwnerMeter2752.md, Offers and termination. -/
namespace Alias29.U2752.LogCap.OwnerWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Stores.OwnerOffer
open SignerLog (image)
open SignerLog.Scan
open OwnerPass
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

variable {l : Tree} {s t u : MachineState}

theorem submit_fixed (h : Hash) (pc : s.pc = l.base)
    (ctrl : s.getReg .x3 = 0x100000) (sp : s.getReg .x2 = 0x18d0)
    (more : count s ≠ 0) (pair : Pair (regs s)) :
    ∃ u, FixedSegment image h (fun v => u = v) s 1 39 ∧
      Answered l s u (h (query s)) := by
  obtain ⟨u,pre,pos,_,_,_,_,_⟩ := check pc ctrl
  obtain ⟨t,all,called⟩ := submit pc ctrl more pair
  have run := remove_unit (j := 20) pre all rfl
  obtain ⟨pkt,op⟩ := called.packet_run sp
  have first : Walk.ownerCheck (before l) 2 s.pc := by rw [pc]; cases l <;> decide +kernel
  have rest : Walk.ownerCheck (before l) 20 u.pc := by
    rw [pos,if_neg more]; cases l <;> decide +kernel
  have pack : Walk.ownerCheck (before l) 17 t.pc := by rw [called.pc]; cases l <;> decide +kernel
  have a := Walk.ownerSteps (before_old l) (before_new l) first pre le_rfl
  have b := Walk.ownerSteps (before_old l) (before_new l) rest run le_rfl
  have d := Walk.ownerSteps (before_old l) (before_new l) pack pkt le_rfl
  have atHash : (packet t).pc = 0x2130 := rfl
  have words : CodeAt image 0x20ec packetCode := (before_new l).2.1
  have hf : fetch image (packet t) = some (.base .ECALL) :=
    (CodeAt.fetch_at words 17 0x73 rfl _ atHash).trans rfl
  refine ⟨_,?_,called.answered _⟩
  have ask : FixedSegment image h (fun v => answer t (h (query s)) = v) (packet t)
      ((hashInput (packet t)).blocks + 0) 0 := by
    refine .hash hf op.mode op.valid (.next ?_)
    rw [op.input]
    rfl
  rw [op.input] at ask
  exact .steps ((a.trans b).trans d) ask

#print axioms submit_fixed
end Alias29.U2752.LogCap.OwnerWalk
