import SignLogA5ReachPacket2752
import SignLogA5Credit2752

/-! Exact callback charge including the capped status-four branch. See A5Reach2752.md. -/
namespace Alias29.U2752.LogCap.OwnerPass
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer (Tree query miss_return Outside)
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Callback (Done status Away)
open SignerLog (image)
open SignerLog.Scan
open TargetStages.Issue (Prefix ownerStop)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

variable {l : Tree} {s : MachineState} {h : Hash}

open TargetStages.RowWindow (Charge)
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Callback (drawn)

theorem billedRefusal (h : Hash) (pc : s.pc = l.pc 22)
    (four : s.getReg .x10 = 4) (ra : s.getMem 0x100000 = l.link) :
    ∃ t, Charge h s t 0 17 ∧ t.pc = l.link ∧ t.getReg .x10 = 0 ∧
      t.getReg .x2 = s.getReg .x2 ∧ t.mem = s.mem := by
  obtain ⟨u,_,pre,pos,zero,_,f⟩ := restored pc
  let v := u.setPC (l.pc 55)
  have step : ordinaryStep u (.base (.BEQ .x9 .x0 80)) = some v := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,if_true,pos,
      zero.mpr four,show u.getReg .x0 = 0 from rfl,beq_self_eq_true]
    unfold v
    cases l <;> rfl
  have atMiss : v.pc = l.pc 55 := rfl
  obtain ⟨t,run,back,flag,sp,_,mem⟩ := miss_return atMiss f.ctrl (f.ra ra)
  have ok : Walk.ownerCheck (suffix l) 3 v.pc := by rw [atMiss]; cases l <;> decide +kernel
  have tail := Walk.ownerSteps (suffix_old l) (suffix_new l) ok run le_rfl
  have last : Steps image u 4 4 t := .step (branch_new pos) step tail
  exact ⟨t,⟨fun _ ok => .steps (pre.trans last) (.next ok),17,
    TargetStages.Issue.OwnerExit.stopped h (pre.trans last)
    (by rw [back]; cases l <;> decide),le_rfl⟩,back,flag,sp.trans f.state,mem.trans f.mem⟩

theorem Ready.billed (ready : Ready l s) (h : Hash) :
    ∃ t o, Charge h s t 1 o ∧ o ≤ 12295 ∧
      ((t.pc = l.link ∧ t.getReg .x10 = 0 ∧ t.getReg .x2 = 0x18d0 ∧
        ∀ p, Away p → t.getMem p = s.getMem p) ∨
       (Done l s t (h (query s)) ∧ (¬ drawn s (h (query s)) → o ≤ 168))) := by
  obtain ⟨u,first,out⟩ := billedEnter h ready.pc ready.ctrl ready.sp ready.more ready.pair
  obtain ⟨v,d,c,run,r,lim,cheap,_⟩ :=
    Signer.Scan.Stores.OwnerOffer.Callback.Capped.after_hash out ready.sp ready.table
  have body : Charge h u v 0 c := by
    refine ⟨fun _ ok => .steps run (.next ok),d,TargetStages.Issue.OwnerExit.stopped h run
      (by rw [r.pc]; cases l <;> decide),?_⟩
    have := run.le_cycles
    omega
  have head := first.trans body
  have choices : status s (h (query s)) = 0 ∨ status s (h (query s)) = 1 ∨
      status s (h (query s)) = 4 := by
    unfold status
    split_ifs <;> simp
  rcases or_assoc.mpr choices with ordinary|four
  · obtain ⟨t,k,⟨cost,last⟩,bound,done⟩ := ordinary_return r ready.link ready.pair ordinary
    have go : v.getReg .x10 ≠ 4 := by
      rw [r.result]
      rcases ordinary with eq|eq <;> rw [eq] <;> decide
    have le := returnCost r.pc go last bound
    have tail : Charge h v t 0 cost := by
      refine ⟨fun _ ok => .steps last (.next ok),k,stopped_return h ⟨_,last⟩ done,?_⟩
      have := last.le_cycles
      omega
    refine ⟨t,39+c+cost,head.trans tail,by omega,.inr ⟨done,?_⟩⟩
    intro no
    have := cheap no
    omega
  have link := (r.frame 0x100000 (by unfold Away Outside; decide)).trans ready.link
  obtain ⟨t,tail,back,flag,sp,mem⟩ := billedRefusal h r.pc (r.result.trans four) link
  refine ⟨t,39+c+17,head.trans tail,by omega,.inl ⟨back,flag,sp.trans r.state,?_⟩⟩
  intro p hp
  rw [MachineState.getMem,mem]
  exact r.frame p hp

#print axioms billedRefusal
#print axioms Ready.billed
end Alias29.U2752.LogCap.OwnerPass
