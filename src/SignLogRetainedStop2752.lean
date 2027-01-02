import SignLogRetainedBankFuel2752
import SignLogA5Startup2752
import SignLogCapBootFront2752
import SignLogCapBootSpan2752
import SignLogOwnerFront2752
import SignLogTargetTail2752
import SignLogStoppedLink2752
import RunOutputFailure

/-! See SignLogRetainedStops2752.md. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Images.FieldTree (Node)
open Alias29.U2752.Top (root scanFull)
open Signer.TopTokens (mark)
open SignerLog (sub image)
open SignerLog.Scan (ExitLink Succeeds stopped_link logInv_nil)
open SignerLog.Scan.TargetStages (startup Started visit tailLoaded OwnerStartup owner_startup)
open SignerLog.Scan.TargetStages.Retry.A5 (ScanKept)
open Uniform2752.GiveUp.Phys (jobPhys)
open Uniform2752.GiveUp.Phys.LogCapPrefix (capDriver)
open SignLogCapPotential (stopped)
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000

variable {sk : SecretKey} {m : Message} {h : Hash} {tree : MachineState} {p : Node × Node}

theorem BootProof.Returned.initialKeptScan (ret : BootProof.Returned sk m h p tree)
    (pair : evalWithAnswerFn h (root scanFull sk) = some p) :
    ExitLink image h (tailEntry sk m) (evalWithAnswerFn h (startup sk m)) 4416150000 ∧
      OwnerStartup sk m h ∧ Started sk m h (evalWithAnswerFn h (startup sk m)) ∧
      ScanKept (tailEntry sk m) tree h (mark p) [] 0 0 (evalWithAnswerFn h (startup sk m)) := by
  obtain ⟨d,room,safe,span⟩ := ret.boot
  have limit := room.trans (show 4416150000 ≤ CYCLE_LIMIT by decide +kernel)
  obtain ⟨same,ticks⟩ := boot_before_scan d.pc (by omega)
  have frame : BootFrame (tailEntry sk m) tree h p (bootRun sk m h).1 := by rw [same]; exact d
  obtain ⟨l,r⟩ := Top.root_small h sk pair
  have pads : PadZero (bootRun sk m h).1 := by rw [same]; exact span.pads
  have carry : Carry (tailEntry sk m) tree h (mark p) (bootRun sk m h).1 :=
    ⟨frame.saved,frame.table,frame.tokens.tokens,frame.path,frame.high,frame.seed,frame.counts,
      ⟨p,⟨rfl,frame.identity⟩,frame.tokens,Top.quotient_lt l,Top.quotient_lt r⟩,pads⟩
  obtain ⟨⟨fs,scan⟩,steps,trace⟩ := boot_front d.pc limit frame.state frame.counter frame.paid
    ⟨frame.bitmap,logInv_nil frame.log⟩ carry
  have empty : fs = [] := List.length_eq_zero_iff.mp scan.length
  subst fs
  have start : Started sk m h (evalWithAnswerFn h (startup sk m)) :=
    ⟨by rw [trace]; exact safe,rfl⟩
  refine ⟨?_,owner_startup d room span,start,⟨scan,?_⟩⟩
  · have cost : frontSteps sk m h ≤ 4416150000 := by rw [steps,ticks]; exact room
    have link := stopped_link image h scanStop CYCLE_LIMIT (tailEntry sk m)
    rw [startup,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
    exact link.weaken cost
  · rw [startup_eq_first d.pc limit d.state d.counter d.paid]
    apply SignerLog.Scan.TargetStages.Retry.A5.BankFrom.move (s := (evalWithAnswerFn h (bothRun sk m)).1)
      ⟨(BootProof.banksAtBoot d.pc).1,ret.keptBoot⟩
    apply Alias29.U2752.Retained.Kept.of_frame
    intro q hq
    unfold Alias29.U2752.Retained.Bank at hq
    exact first_mem _ q (by omega)

theorem BootProof.Returned.initialIssue (ret : BootProof.Returned sk m h p tree)
    (pair : evalWithAnswerFn h (root scanFull sk) = some p) :
    OwnerStartup sk m h ∧ Started sk m h (evalWithAnswerFn h (startup sk m)) ∧
      ScanKept (tailEntry sk m) tree h (mark p) [] 0 0 (evalWithAnswerFn h (startup sk m)) :=
  (ret.initialKeptScan pair).2

theorem BootProof.Returned.initialKeptOfPaid (ret : BootProof.Returned sk m h p tree)
    (pair : evalWithAnswerFn h (root scanFull sk) = some p)
    (paid : OwnerStartup sk m h → Started sk m h (evalWithAnswerFn h (startup sk m)) →
      PaidProgressKept (tailEntry sk m) tree h (mark p) (visit sk m)) :
    ∃ s, ExitLink image h (tailEntry sk m) s 4416150000 ∧
      ScanKept (tailEntry sk m) tree h (mark p) [] 0 0 s ∧
      PaidProgressKept (tailEntry sk m) tree h (mark p) (visit sk m) := by
  obtain ⟨link,front,start,scan⟩ := ret.initialKeptScan pair
  exact ⟨_,link,scan,paid front start⟩

theorem BootProof.Returned.stopsOfPaid (ret : BootProof.Returned sk m h p tree)
    (pair : evalWithAnswerFn h (root scanFull sk) = some p)
    (paid : OwnerStartup sk m h → Started sk m h (evalWithAnswerFn h (startup sk m)) →
      PaidProgressKept (tailEntry sk m) tree h (mark p) (visit sk m))
    (miss : (evalWithAnswerFn h (sub.run .sign (sk,m))).output = none) :
    stopped (capDriver (jobPhys (mark p) (visit sk m)) m (tailEntry sk m)) 0 0 [] h = 1 := by
  obtain ⟨s,link,scan,progress⟩ := ret.initialKeptOfPaid pair paid
  unfold stopped
  split
  · rfl
  next no =>
    have issues : Issues (tailEntry sk m) h m (mark p) (visit sk m)
        (SignLogCapPotential.N - 0) 0 0 [] := Bool.eq_false_iff.mpr no
    have done := issueFuelKept (tailLoaded sk m) progress scan issues
    have actual : Succeeds image h (tailEntry sk m) CYCLE_LIMIT := link.success done reserve_room
    exact ((sub.run_output_eq_none_iff h .sign (sk,m)).mp miss (actual CYCLE_LIMIT le_rfl)).elim

#print axioms BootProof.Returned.initialKeptScan
#print axioms BootProof.Returned.initialIssue
#print axioms BootProof.Returned.initialKeptOfPaid
#print axioms BootProof.Returned.stopsOfPaid
end Alias29.U2752.LogCap
