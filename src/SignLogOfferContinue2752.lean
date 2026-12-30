import SignLogOfferBack2752


/-! See docs/reduction/SignLogOfferBack2752.md. -/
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

theorem non_stop (pc : s.pc = (parent l).pc 22) (go : s.getReg .x10 ≠ 4) :
    ∃ t, Steps Signer.image s 15 15 t ∧ Quiet image (stop l) s t 15 ∧
      t.pc = (if s.getReg .x10 = 0 then (parent l).pc 37 else (parent l).pc 47) ∧
      Restored s t := by
  obtain ⟨u,run,q,pos,zero,x,f⟩ := restored pc
  let v := u.setPC ((parent l).pc 36)
  have op : fetch Signer.image u = some (.base (.BEQ .x9 .x0 84)) :=
    (CodeAt.fetch_at (Stores.UpperOffer.code_at (parent l)) 35 0x04048a63 rfl u pos).trans rfl
  have act (off : BitVec 13) : ordinaryStep u (.base (.BEQ .x9 .x0 off)) = some v := by
    have ne := mt zero.mp go
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,if_true,pos,
      show u.getReg .x0 = 0 from rfl,beq_false_of_ne ne,Bool.false_eq_true,if_false]
    unfold v
    cases l <;> rfl
  have pos' : v.pc = (parent l).pc 36 := rfl
  have e := Stores.UpperOffer.run (parent l) 36 1 status (by decide) (by decide) rfl v pos' trivial
  have last := tail_run (l := l) (n := 1) (by rw [pos']; cases l <;> decide +kernel) e le_rfl
  have middle : Steps Signer.image u 2 2 (post status.res v ((parent l).pc 36)) :=
    .step op (act _) e
  refine ⟨_,run.trans middle,combine q (.step (go35 pos) (branch_new pos) (act _) last),
    ?_,⟨f.ctrl,f.state,f.snapshot,f.mem⟩⟩
  have val : v.getReg .x10 = s.getReg .x10 := x
  simp only [post,SymState.toState_pc,status.res,E.eval,CmpOp.eval,bne_iff_ne,val]
  change (if s.getReg .x10 ≠ 0 then 0x102c else 0x1004) + ((parent l).pc 36 - 0x1000) = _
  split_ifs <;> first | contradiction | (cases l <;> rfl)

theorem short_return (pc : s.pc = (parent l).pc 22) (go : s.getReg .x10 ≠ 4)
    (all : Steps Signer.image s 20 c t) : Quiet image (stop l) s t 20 := by
  obtain ⟨v,pre,q,pos,_⟩ := non_stop pc go
  obtain ⟨_,run⟩ := Walk.remove (j := 5) pre all rfl
  have ok : Walk.short (suffix l) 5 v.pc := by
    rw [pos]
    split <;> cases l <;> decide +kernel
  exact combine q (tail_run ok run le_rfl)

private theorem check_more {h : Tree} (pc : s.pc = h.pc 37) (ctrl : s.getReg .x3 = 0xb2000) :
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

theorem resume_run (pc : s.pc = (parent l).pc 22) (no : s.getReg .x10 = 0)
    (more : count s ≠ 0) (all : Steps Signer.image s k c t)
    (le : k = (if (saved s).pass = 0 then 25 else 24)) :
    Quiet image (stop l) s t k := by
  obtain ⟨v,pre,q,pos,f⟩ := non_stop pc (by rw [no]; decide)
  have here := pos.trans (if_pos no)
  obtain ⟨u,test,whereAt,g⟩ := check_more here f.ctrl
  rw [f.count,if_neg more] at whereAt
  have r := tail_run (l := l) (n := 2) (by rw [here]; cases l <;> decide +kernel) test le_rfl
  have d := f.thenSame g
  have valid : ports.res.obligs u := by
    simp only [Result.obligs,ports.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,d.ctrl]
    decide
  have port := Stores.UpperOffer.run (parent l) 39 7 ports (by decide) (by decide) rfl u whereAt valid
  let w := post ports.res u ((parent l).pc 39)
  have front := tail_run (l := l) (n := 7) (by rw [whereAt]; cases l <;> decide +kernel) port le_rfl
  have eq : k = 24 + (k-24) := by split at le <;> omega
  obtain ⟨_,run⟩ := Walk.remove ((pre.trans test).trans port) all eq
  have ok : Walk.short (suffix l) (k-24) w.pc := by
    rw [le]
    by_cases pass : (saved s).pass = 0
    · have here : w.pc = (parent l).pc 46 := by
        simp only [w,post,SymState.toState_pc,ports.res,E.eval,CmpOp.eval,bne_iff_ne]
        have same : u.getReg .x7 = (saved s).pass := congrArg Snapshot.pass d.snapshot
        rw [same,pass]
        cases l <;> rfl
      rw [if_pos pass,here]
      cases l <;> decide +kernel
    · rw [if_neg pass]
      rfl
  rw [eq]
  exact combine (combine (combine q r) front) (tail_run ok run le_rfl)

theorem select_run (pc : s.pc = (parent l).pc 22) (yes : s.getReg .x10 = 1)
    (good : ¬ ((saved s).pass = 0 ∧ (saved s).twins ≠ 0))
    (all : Steps Signer.image s k c t) (le : k = (if (saved s).pass = 0 then 25 else 24)) :
    Quiet image (stop l) s t k := by
  obtain ⟨v,pre,q,pos,f⟩ := non_stop pc (by rw [yes]; decide)
  have here := pos.trans (if_neg (by rw [yes]; decide))
  obtain ⟨u,j,test,size,whereAt,g⟩ := Stores.UpperOffer.choose here f.ctrl
  rw [f.snapshot,if_neg good] at whereAt
  rw [f.snapshot] at size
  have eq : k = 15+j+8 := by rw [le,size]; split <;> rfl
  obtain ⟨_,run⟩ := Walk.remove (pre.trans test) all eq
  have r := tail_run (l := l) (n := 2) (by rw [here]; cases l <;> decide +kernel)
    test (by rw [size]; split <;> decide)
  have ok : Walk.short (suffix l) 8 u.pc := by rw [whereAt]; cases l <;> decide +kernel
  rw [eq]
  exact combine (combine q r) (tail_run ok run le_rfl)

end Alias29.U2752.SignerLog.Scan.Offers
