import RunOutputExact
import SignLogRecordedWriter2752
import SignLogCapIssueExecute2752
import SignLogS11Miss2752

/-! See SignLogRecordedResult2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.CapIssue.Recorded
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 3400000

open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Contest (machinePrograms)
open Alias29.U2752.LogCap (tailEntry)
open Alias29.U2752.SignerLog.History (im)

variable {sk : SecretKey} {m : Message} {h : Hash} {z T : MachineState}

private theorem endpoint (path : Issued.Path h im False (Issued.Halt im) z) :
    ∃ t, Arrived z h t ∧ Issued.Halt im t := by
  induction path with
  | next done => exact ⟨_,.next rfl,done⟩
  | steps step _ ih =>
    obtain ⟨u,pre,done⟩ := ih
    exact ⟨u,.steps step pre,done⟩
  | hash op _ ih =>
    obtain ⟨u,pre,done⟩ := ih
    exact ⟨u,.hash op pre,done⟩
  | miss bad | fault bad | stop bad => exact bad.elim

theorem executed {n : Nat}
    (ok : (evalWithAnswerFn h (Riscv.execute im n z)).exit = .success) :
    let t := (evalWithAnswerFn h (Riscv.execute im n z)).state
    Arrived z h t ∧ Issued.Halt im t := by
  obtain ⟨u,pre,done⟩ := endpoint (path_of_success ok)
  have path : Issued.Path h im False (fun s => s = u) z := pre
  have eq := (path.sound (P := fun s => s = u) (fun s e => ⟨e.symm ▸ done,e⟩) n).1 ok
  dsimp only
  rw [eq]
  exact ⟨pre,done⟩

theorem selectedOfHalt (run : Arrived (tailEntry sk m) h T) (halt : Issued.Halt im T) :
    ∃ roots tree,
      evalWithAnswerFn h (Alias29.U2752.Top.root Alias29.U2752.Top.scanFull sk) = some roots ∧
      LogCap.BootProof.Returned sk m h roots tree ∧ SelectionAt sk m h roots tree T := by
  cases root : evalWithAnswerFn h (Alias29.U2752.Top.root Alias29.U2752.Top.scanFull sk) with
  | none =>
    obtain ⟨t,pre,pc,zero⟩ := LogCap.BootProof.outerMiss sk m h root
    have reject : Issued.Path h im True (fun _ => False) (tailEntry sk m) :=
      pre.continueWith (CapIssue.miss pc zero)
    exact (run.halt_post halt reject fun _ bad => bad.elim).elim
  | some roots =>
    obtain ⟨tree,ret,sel⟩ := selectedRun root run halt
    exact ⟨roots,tree,rfl,ret,sel⟩

theorem selectedOfResult {buf : Bytes 2752}
    (out : evalWithAnswerFn h (machinePrograms sub .sign (sk,m)) = some buf) :
    ∃ roots tree T,
      evalWithAnswerFn h (Alias29.U2752.Top.root Alias29.U2752.Top.scanFull sk) = some roots ∧
      LogCap.BootProof.Returned sk m h roots tree ∧
      Arrived (tailEntry sk m) h T ∧ Issued.Halt im T ∧
      readOutput sub.sizes sub.layout .sign T = buf ∧
      SelectionAt sk m h roots tree T := by
  have result : (evalWithAnswerFn h (sub.run .sign (sk,m))).output = some buf := by
    simpa only [machinePrograms,evalWithAnswerFn_map] using out
  have ok : (evalWithAnswerFn h (Riscv.execute im CYCLE_LIMIT (tailEntry sk m))).exit =
      .success := (sub.run_output_isSome_iff h .sign (sk,m)).mp (congrArg Option.isSome result)
  obtain ⟨run,halt⟩ := executed ok
  obtain ⟨roots,tree,root,ret,sel⟩ := selectedOfHalt run halt
  have bytes := Option.some.inj ((sub.run_output_of_success h .sign (sk,m) ok).symm.trans result)
  exact ⟨roots,tree,_,root,ret,run,halt,bytes,sel⟩

#print axioms endpoint
#print axioms executed
#print axioms selectedOfHalt
#print axioms selectedOfResult
end Alias29.U2752.SignerLog.CapIssue.Recorded
end
