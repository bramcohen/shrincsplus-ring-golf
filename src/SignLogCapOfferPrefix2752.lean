import SignLogOfferReserve2752

/-! The common return prefix from docs/reduction/LogCapOfferReserve2752.md.
Adapted from the windows in SignLogOfferContinue2752. -/
namespace Alias29.U2752.SignerLog.Scan.Offers
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Attached (Layer resultPC)
open Attached.Route.LowerCall (parent link)
open Stores.UpperOffer (Tree Pair regs count code packetCode packet query answer Called Answered)
open TargetStages (stop)
open TargetStages.Issue (Prefix TracePrefix)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

open Stores.UpperOffer (part post saved Same Restored remaining status ports Snapshot)
open PathWindow (Quiet)
variable {l : Layer} {s t u v : MachineState} {h : Hash} {k c : Nat}

private theorem head_steps (pc : s.pc = (parent l).pc 22) (go : s.getReg .x10 ≠ 4) :
    ∃ t, Steps image s 15 15 t ∧
      t.pc = (if s.getReg .x10 = 0 then (parent l).pc 37 else (parent l).pc 47) ∧
      Restored s t := by
  obtain ⟨u,run,_,pos,zero,x,f⟩ := restored pc
  let v := u.setPC ((parent l).pc 36)
  have ok : Walk.short (before l) 13 s.pc := by rw [pc]; cases l <;> decide +kernel
  have pre := (Walk.shorter l (before_old l) (before_new l) ok run le_rfl).1
  have act (off : BitVec 13) : ordinaryStep u (.base (.BEQ .x9 .x0 off)) = some v := by
    have ne := mt zero.mp go
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,if_true,pos,
      show u.getReg .x0 = 0 from rfl,beq_false_of_ne ne,Bool.false_eq_true,if_false]
    unfold v
    cases l <;> rfl
  have pos' : v.pc = (parent l).pc 36 := rfl
  have e := Stores.UpperOffer.run (parent l) 36 1 status (by decide) (by decide) rfl v pos' trivial
  have one : Walk.short (suffix l) 1 v.pc := by rw [pos']; cases l <;> decide +kernel
  have last := (Walk.shorter l (suffix_old l) (suffix_new l) one e le_rfl).1
  have middle : Steps image u 2 2 (post status.res v ((parent l).pc 36)) :=
    .step (branch_new pos) (act _) last
  refine ⟨_,pre.trans middle,?_,⟨f.ctrl,f.state,f.snapshot,f.mem⟩⟩
  have val : v.getReg .x10 = s.getReg .x10 := x
  simp only [post,SymState.toState_pc,status.res,E.eval,CmpOp.eval,bne_iff_ne,val]
  change (if s.getReg .x10 ≠ 0 then 0x102c else 0x1004) + ((parent l).pc 36 - 0x1000) = _
  split_ifs <;> first | contradiction | (cases l <;> rfl)

private theorem meter_more {h : Tree} (pc : s.pc = h.pc 37) (ctrl : s.getReg .x3 = 0xb2000) :
    ∃ t, Steps Signer.image s 2 2 t ∧ t.pc = (if count s = 0 then h.pc 55 else h.pc 39) ∧
      Same s t := by
  have ok : remaining.res.obligs s := by
    simp only [Result.obligs,remaining.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ctrl]
    decide
  let u := post remaining.res s (h.pc 37)
  have val : u.getReg .x8 = (count s).zeroExtend 64 := by
    simp only [u,post,SymState.toState_getReg,remaining.res,RegFile.get,E.eval,BinOp.eval,ctrl]
    rfl
  refine ⟨u,Stores.UpperOffer.run h 37 2 remaining (by decide) (by decide) rfl s pc ok,?_,⟨ctrl,rfl,rfl,rfl⟩⟩
  change (if u.getReg .x8 == 0 then 0x1048 else 0x1008) + (h.pc 37 - 0x1000) = _
  simp only [val,beq_iff_eq,Stores.UpperOffer.count_zero]
  split <;> cases h <;> rfl

theorem continue_prefix (pc : s.pc = (parent l).pc 22) (no : s.getReg .x10 = 0)
    (more : count s ≠ 0) : ∃ t, Steps image s 24 24 t := by
  obtain ⟨v,pre,pos,f⟩ := head_steps pc (by rw [no]; decide)
  have here := pos.trans (if_pos no)
  obtain ⟨u,test,whereAt,g⟩ := meter_more here f.ctrl
  rw [f.count,if_neg more] at whereAt
  have two : Walk.short (suffix l) 2 v.pc := by rw [here]; cases l <;> decide +kernel
  have r := (Walk.shorter l (suffix_old l) (suffix_new l) two test le_rfl).1
  have d := f.thenSame g
  have valid : ports.res.obligs u := by
    simp only [Result.obligs,ports.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,d.ctrl]
    decide
  have port := Stores.UpperOffer.run (parent l) 39 7 ports (by decide) (by decide) rfl u whereAt valid
  have seven : Walk.short (suffix l) 7 u.pc := by rw [whereAt]; cases l <;> decide +kernel
  have z := (Walk.shorter l (suffix_old l) (suffix_new l) seven port le_rfl).1
  exact ⟨_,(pre.trans r).trans z⟩

theorem continue_cost (pc : s.pc = (parent l).pc 22) (no : s.getReg .x10 = 0)
    (more : count s ≠ 0) (run : Steps image s k c t) (le : k ≤ 25) : c ≤ 28 := by
  obtain ⟨v,pre⟩ := continue_prefix pc no more
  by_cases small : k ≤ 24
  · obtain ⟨_,_,eq⟩ := subtract (k := 24-k) run pre (by omega)
    omega
  · obtain ⟨_,last,eq⟩ := subtract (k := k-24) pre run (by omega)
    have := max_cycles last
    omega

#print axioms continue_prefix
#print axioms continue_cost
end Alias29.U2752.SignerLog.Scan.Offers
