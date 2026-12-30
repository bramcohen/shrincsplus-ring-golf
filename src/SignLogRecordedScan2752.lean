import SignLogRecordedPayment2752
import SignLogA5Actual2752
import SignLogA5FirstReturn2752

/-! See SignLogRecordedScan2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.CapIssue.Recorded
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 3400000

open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Images.FieldTree (Node)
open Alias29.U2752.LogCap (tailEntry VisitProgram answer saltAt)
open Alias29.U2752.SignerLog.History (im)
open Alias29.U2752.SignerLog.Scan.TargetStages (visit startup program)
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (ScanKept)
open Uniform2752.Digest (Place Mark)
open Uniform2752.GiveUp.Phys (selectPhys)
open Uniform2752.Loop (History)
open Uniform2754.Calls.Digest (Stage)
attribute [local irreducible] Alias29.Contest.SaltWire.index Alias29.Contest.SaltWire.hide

variable {sk : SecretKey} {m : Message} {h : Hash} {roots : Node × Node}
    {tree z s T : MachineState} {i j : Nat} {fs : History Place}

open Alias29.U2752.SignerLog.Scan.TargetStages (OwnerStartup Started)
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (PaidKept)
open Alias29.U2752.Signer.TopTokens (mark)

theorem follow
    (ret : LogCap.BootProof.Returned sk m h roots tree)
    (root : evalWithAnswerFn h (Alias29.U2752.Top.root Alias29.U2752.Top.scanFull sk) = some roots)
    (front : OwnerStartup sk m h) (start : Started sk m h (evalWithAnswerFn h (startup sk m)))
    (fuel : Nat) (bound : i + fuel = 2^25)
    (past : Arrived (tailEntry sk m) h s)
    (scan : ScanKept (tailEntry sk m) tree h (mark roots) fs i j s)
    (trace : Trace (tailEntry sk m) h (mark roots) (visit sk m) i j fs) :
    Issued.Path h im True (SelectionAt sk m h roots tree) s := by
  induction fuel generalizing i j fs s with
  | zero =>
    have hi : i < 2^25 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) scan.1.live.2
    exact False.elim (Nat.not_lt_of_ge (Nat.le_of_eq bound.symm) hi)
  | succ fuel ih =>
    obtain ⟨n,c,t,step,_,route⟩ := dispatchRecorded scan
    have pre : Arrived s h t := by
      have call := LogCap.call scan.1
      exact .steps call.prep (.hash call.atHash (.steps step (.next rfl)))
    have here := past.trans pre
    apply pre.continueWith
    have smaller : i+1+fuel = 2^25 := by
      rw [Nat.add_right_comm,Nat.add_assoc,bound]
    rcases route with ⟨miss,again | stop⟩ | ⟨p,sel,pay⟩
    · exact ih smaller here again (trace.skip miss)
    · exact rejectPath stop.2
    · let x : Scan.TargetStages.Retry.A5.Paid :=
        ⟨sk,m,h,roots,tree,fs,i,j,s,t,p,root,ret,front,start,scan.1,sel,pay⟩
      have kept : PaidKept x := ⟨scan.2⟩
      refine bindArrived (paidPath kept) ?_
      rintro y atY (⟨f,bad,next⟩ | ⟨win,selected⟩)
      · exact ih (i := i+1) (j := j+1) (fs := (p,f)::fs)
          smaller (here.trans atY) next (trace.retry sel bad)
      · apply (selected_path y selected (.next rfl)).bind
        intro T result
        exact .next ⟨i,j,fs,p,s,y,trace,scan,past,sel,win,here.trans atY,selected,result⟩

theorem selectedOfReturned
    (ret : LogCap.BootProof.Returned sk m h roots tree)
    (root : evalWithAnswerFn h (Alias29.U2752.Top.root Alias29.U2752.Top.scanFull sk) = some roots)
    (run : Arrived (tailEntry sk m) h T) (halt : Issued.Halt im T) :
    SelectionAt sk m h roots tree T := by
  obtain ⟨front,start,scan⟩ := ret.initialIssue root
  have past : Arrived (tailEntry sk m) h (evalWithAnswerFn h (startup sk m)) := by
    rw [startup,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
    exact stopped image h (fun s => s.pc = 0x1238) CYCLE_LIMIT (tailEntry sk m)
  have path := follow ret root front start (2^25) (i := 0) rfl past scan .start
  exact run.halt_post halt (past.continueWith path) fun _ out => out.halt

theorem selectedRun
    (root : evalWithAnswerFn h (Alias29.U2752.Top.root Alias29.U2752.Top.scanFull sk) = some roots)
    (run : Arrived (tailEntry sk m) h T) (halt : Issued.Halt im T) :
    Selection sk m h roots T := by
  obtain ⟨tree,ret⟩ := (LogCap.BootProof.topAgreement sk m h roots root).returned
  exact ⟨tree,ret,selectedOfReturned ret root run halt⟩

#print axioms follow
#print axioms selectedOfReturned
#print axioms selectedRun
end Alias29.U2752.SignerLog.CapIssue.Recorded
end
