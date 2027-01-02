import R9aPaymentScan2752
import SignLogA5Startup2752
import SignLogA5BootGoal2752

/-! Preserve arrival at the banked startup. See R9aPaymentSearch2752.md. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Images.FieldTree (Node)
open Alias29.U2752.Top (root scanFull)
open Signer.TopTokens (mark)
open SignerLog (sub image)
open SignerLog.Scan (ExitLink Succeeds stopped_link logInv_nil)
open SignerLog.Scan.TargetStages (startup Started OwnerStartup owner_startup)
open SignerLog.Scan.TargetStages.Retry.A5 (ScanB)
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000

variable {sk : SecretKey} {m : Message} {h : Hash} {tree : MachineState} {p : Node × Node}

theorem BootProof.Returned.arrivedBank (ret : BootProof.Returned sk m h p tree)
    (pair : evalWithAnswerFn h (root scanFull sk) = some p) :
    let v := evalWithAnswerFn h (startup sk m)
    SignerLog.CapIssue.Arrived (tailEntry sk m) h v ∧
      ScanB (tailEntry sk m) tree h (mark p) [] 0 0 v ∧
      Started sk m h v ∧ OwnerStartup sk m h := by
  dsimp only
  obtain ⟨d,room,safe,span⟩ := ret.boot
  have limit := room.trans (show 4416150000 ≤ CYCLE_LIMIT by decide +kernel)
  obtain ⟨same,ticks⟩ := boot_before_scan d.pc (by omega)
  have frame : BootFrame (tailEntry sk m) tree h p (bootRun sk m h).1 := by rw [same]; exact d
  obtain ⟨l,r⟩ := Top.root_small h sk pair
  have pads : PadZero (bootRun sk m h).1 := by rw [same]; exact span.pads
  have carry : Carry (tailEntry sk m) tree h (mark p) (bootRun sk m h).1 :=
    ⟨frame.saved,frame.table,frame.tokens.tokens,frame.path,frame.high,frame.seed,frame.counts,
      ⟨p,rfl,frame.tokens,Top.quotient_lt l,Top.quotient_lt r⟩,pads⟩
  obtain ⟨⟨fs,scan⟩,steps,trace⟩ := boot_front d.pc limit frame.state frame.counter frame.paid
    ⟨frame.bitmap,logInv_nil frame.log⟩ carry
  have empty : fs = [] := List.length_eq_zero_iff.mp scan.length
  subst fs
  have start : Started sk m h (evalWithAnswerFn h (startup sk m)) :=
    ⟨by rw [trace]; exact safe,rfl⟩
  refine ⟨?_,⟨scan,?_⟩,start,owner_startup d room span⟩
  · rw [startup,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
    exact SignerLog.CapIssue.stopped image h _ CYCLE_LIMIT (tailEntry sk m)
  · rw [startup_eq_first d.pc limit d.state d.counter d.paid]
    apply (BootProof.banksAtBoot d.pc).1.move
    apply Alias29.U2752.Retained.Kept.of_frame
    intro q hq
    unfold Alias29.U2752.Retained.Bank at hq
    exact first_mem _ q (by omega)

#print axioms BootProof.Returned.arrivedBank
end Alias29.U2752.LogCap
