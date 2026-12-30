import SignLogA5Actual2752
import SignLogCapIssueKey2752

/-! Keep the exact scan state and the boot and selection witnesses together.
See A5Reach2752.md. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Images.FieldTree (Node)
open Alias29.U2752.Top (root scanFull)
open Signer.TopTokens (mark)
open SignerLog (sub image)
open SignerLog.Scan (ExitLink Succeeds stopped_link logInv_nil)
open SignerLog.Scan.TargetStages (startup Started visit tailLoaded owner_startup)
open SignerLog.Scan.TargetStages.Retry.A5 (ScanB SelectedB selected)
open Uniform2752.GiveUp.Phys (jobPhys)
open Uniform2752.GiveUp.Phys.LogCapPrefix (capDriver gaveUpCap gaveUpCap_iff_stopped)
open SignLogCapPotential (stopped)
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000

variable {sk : SecretKey} {m : Message} {h : Hash} {tree : MachineState} {p : Node × Node}

open SignerLog.CapIssue (atScan)

structure AtReturn (sk : SecretKey) (m : Message) (h : Hash) (p : Node × Node)
    (tree : MachineState) : Prop where
  ret : BootProof.Returned sk m h p tree
  start : Started sk m h (atScan (tailEntry sk m) h)
  scan : ScanB (tailEntry sk m) tree h (mark p) [] 0 0 (atScan (tailEntry sk m) h)
  select : SelectedB (tailEntry sk m) tree (atScan (tailEntry sk m) h) h (mark p)
  progress : PaidProgressB (tailEntry sk m) tree h (mark p) (visit sk m)

theorem atScan_eq : atScan (tailEntry sk m) h = evalWithAnswerFn h (startup sk m) := by
  rw [startup,evalWithAnswerFn_bind,evalWithAnswerFn_pure] <;> rfl

theorem BootProof.Returned.exactScan (ret : BootProof.Returned sk m h p tree)
    (pair : evalWithAnswerFn h (root scanFull sk) = some p) : AtReturn sk m h p tree := by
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
  have body := selected sk m h p tree pair ret (owner_startup d room span) start
  refine ⟨ret,?_,?_,?_,paidOfSelectedB body start⟩
  · rw [atScan_eq]; exact start
  · rw [atScan_eq]
    refine ⟨scan,?_⟩
    rw [startup_eq_first d.pc limit d.state d.counter d.paid]
    apply (BootProof.banksAtBoot d.pc).1.move
    apply Alias29.U2752.Retained.Kept.of_frame
    intro q hq
    unfold Alias29.U2752.Retained.Bank at hq
    exact first_mem _ q (by omega)
  · rw [atScan_eq]; exact body

theorem actualReturn (sk : SecretKey) (m : Message) (h : Hash) (p : Node × Node)
    (pair : evalWithAnswerFn h (root scanFull sk) = some p) :
    ∃ tree, AtReturn sk m h p tree := by
  obtain ⟨t,ret⟩ := (BootProof.topAgreement sk m h p pair).returned
  exact ⟨t,ret.exactScan pair⟩

#print axioms atScan_eq
#print axioms BootProof.Returned.exactScan
#print axioms actualReturn
end Alias29.U2752.LogCap
