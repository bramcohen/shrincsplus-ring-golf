import SignLogOwnerLocal2752

/-! The status-four return of the owner callback, kept exactly (trace spec, "Physical
search and callback transitions", on bramcohen/w2-installed-grid). `refused_kept`
strengthens `refused` by the stack register and the whole memory of the state at
l.pc 22. `Ready.total_kept` composes it with `Returned.state` and `Returned.frame`, so
the status-four branch ends at the caller with tag zero, x2 = 0x18d0, and every Away
word unchanged from the offer. -/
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

theorem refused_kept (h : Hash) (pc : s.pc = l.pc 22)
    (four : s.getReg .x10 = 4) (ra : s.getMem 0x100000 = l.link) :
    ∃ t, Prefix image h ownerStop s t 17 ∧ t.pc = l.link ∧ t.getReg .x10 = 0 ∧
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
  exact ⟨t,TargetStages.Issue.OwnerExit.stopped h (pre.trans last)
    (by rw [back]; cases l <;> decide),back,flag,sp.trans f.state,mem.trans f.mem⟩

theorem Ready.total_kept (ready : Ready l s) (h : Hash) :
    ∃ t j, Prefix image h ownerStop s t j ∧ j ≤ 12265 ∧
      ((status s (h (query s)) = 4 ∧ j ≤ 12257 ∧ t.pc = l.link ∧ t.getReg .x10 = 0 ∧
        t.getReg .x2 = 0x18d0 ∧ ∀ p, Away p → t.getMem p = s.getMem p) ∨
       Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Callback.Done l s t (h (query s))) := by
  have choices : status s (h (query s)) = 0 ∨ status s (h (query s)) = 1 ∨
      status s (h (query s)) = 4 := by
    unfold status
    split_ifs <;> simp
  rcases or_assoc.mpr choices with ordinary|four
  · obtain ⟨t,j,path,cost,done⟩ := ready.ordinary ordinary
    exact ⟨t,j,path,cost,.inr done⟩
  obtain ⟨v,i,path,bound,r⟩ := ready.body h
  have link := (r.frame 0x100000 (by unfold Away Outside; decide)).trans ready.link
  obtain ⟨t,tail,back,flag,sp,mem⟩ := refused_kept h r.pc (r.result.trans four) link
  refine ⟨t,_,path.trans tail,by omega,.inl ⟨four,by omega,back,flag,sp.trans r.state,?_⟩⟩
  intro p hp
  rw [MachineState.getMem,mem]
  exact r.frame p hp

#print axioms refused_kept
#print axioms Ready.total_kept
end Alias29.U2752.LogCap.OwnerPass
