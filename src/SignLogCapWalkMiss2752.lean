import SignLogOwnerEnter2752
import SignLogOwnerBack2752

/-! Three ways to return a miss without any further hash call.
See LogCapOwnerMeter2752.md. -/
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
variable {l : Tree} {s : MachineState}

structure Miss (l : Tree) (s t : MachineState) : Prop where
  back : t.pc = l.link
  zero : t.getReg .x10 = 0
  stack : t.getReg .x2 = s.getReg .x2
  mem : t.mem = s.mem

theorem miss (pc : s.pc = l.pc 55) (base : s.getReg .x3 = 0x100000)
    (ra : s.getMem 0x100000 = l.link) :
    ∃ t, Steps image s 3 3 t ∧ Miss l s t := by
  obtain ⟨t,run,back,flag,stack,_,mem⟩ := miss_return pc base ra
  have ok : Walk.ownerCheck (OwnerPass.suffix l) 3 s.pc := by rw [pc]; cases l <;> decide +kernel
  exact ⟨t,Walk.ownerSteps (suffix_old l) (suffix_new l) ok run le_rfl,back,flag,stack,mem⟩

theorem empty_debit (pc : s.pc = l.base) (base : s.getReg .x3 = 0x100000)
    (ra : s.getMem 0x100000 = l.link) (empty : count s = 0) :
    ∃ t, Steps image s 5 5 t ∧ Miss l s t := by
  obtain ⟨u,run,pos,_,ctrl,sp,_,mem⟩ := check pc base
  have ok : Walk.ownerCheck (before l) 2 s.pc := by rw [pc]; cases l <;> decide +kernel
  have first := Walk.ownerSteps (before_old l) (before_new l) ok run le_rfl
  have link : u.getMem 0x100000 = l.link := by rw [MachineState.getMem,mem]; exact ra
  obtain ⟨t,last,out⟩ := miss (pos.trans (if_pos empty)) ctrl link
  exact ⟨t,first.trans last,out.back,out.zero,out.stack.trans sp,out.mem.trans mem⟩

theorem refused (pc : s.pc = l.pc 22) (four : s.getReg .x10 = 4)
    (ra : s.getMem 0x100000 = l.link) :
    ∃ t, Steps image s 17 17 t ∧ Miss l s t := by
  obtain ⟨u,_,pre,pos,zero,_,f⟩ := restored pc
  let v := u.setPC (l.pc 55)
  have step : ordinaryStep u (.base (.BEQ .x9 .x0 80)) = some v := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,if_true,pos,
      zero.mpr four,show u.getReg .x0 = 0 from rfl,beq_self_eq_true]
    unfold v
    cases l <;> rfl
  have atMiss : v.pc = l.pc 55 := rfl
  obtain ⟨t,run,out⟩ := miss atMiss f.ctrl (f.ra ra)
  have last : Steps image u 4 4 t := .step (branch_new pos) step run
  exact ⟨t,pre.trans last,out.back,out.zero,out.stack.trans f.state,out.mem.trans f.mem⟩

#print axioms miss
#print axioms empty_debit
#print axioms refused
end Alias29.U2752.LogCap.OwnerWalk
