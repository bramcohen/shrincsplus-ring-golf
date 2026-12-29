import SignLogBoot2752
import SignLogActualCover2752

/-! See SignLogBootCover2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.Images.FieldTree (Node)
open Alias29.U2752.KeygenPath (selfRunUntil)
open Alias29.U2752.Top (root scanFull)
open Alias29.U2752.Signer.Scan (Records Invariant)
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.GiveUp.Phys (jobPhys)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {sk : SecretKey} {m : Message} {h : Hash} {v : MachineState}
    {a b : ℕ} {inv : Invariant} {p : Node × Node}

theorem boot_success
    (frame : BootFrame (tailEntry sk m) h inv (bootRun sk m h).1)
    (tokens : Signer.TopTokens.Stored (bootRun sk m h).1 p)
    (budget : (bootRun sk m h).2.steps + 28 ≤ a)
    (start : Started sk m h v) (recOk : Records inv)
    (lower : LowerPaths (tailEntry sk m) h (Signer.TopTokens.mark p) inv v b)
    (room : Room a b)
    (ok : WillIssue (tailEntry sk m) h m (Signer.TopTokens.mark p) (visit sk m) (2^25) 26 []) :
    Succeeds image h (tailEntry sk m) CYCLE_LIMIT := by
  have first : ExitLink image h (tailEntry sk m) (bootRun sk m h).1 (bootRun sk m h).2.steps :=
    stopped_link image h (fun s => s.pc = 0x11cc) CYCLE_LIMIT (tailEntry sk m)
  have last := boot_steps frame.pc frame.state frame.counter
  have link := (first.trans (ExitLink.steps last)).weaken budget
  exact link.success (issue_fuel recOk (tailLoaded sk m)
    (lower.paid start recOk) (frame.live tokens) ok) room

theorem actualCover_of_boot (paths : ∀ (h : Hash) (p : Node × Node),
    evalWithAnswerFn h (root scanFull sk) = some p →
    ∃ inv v a b, BootFrame (tailEntry sk m) h inv (bootRun sk m h).1 ∧
      Signer.TopTokens.Stored (bootRun sk m h).1 p ∧
      (bootRun sk m h).2.steps + 28 ≤ a ∧ Started sk m h v ∧ Records inv ∧
      LowerPaths (tailEntry sk m) h (Signer.TopTokens.mark p) inv v b ∧ Room a b) :
    ActualCover sk m := by
  intro h p pair miss
  obtain ⟨inv,v,a,b,frame,tokens,budget,start,recOk,lower,room⟩ := paths h p pair
  apply (RetryPrefix.gaveUp_iff _ _ _ _ _ _).2
  by_contra no
  have done := boot_success frame tokens budget start recOk lower room (Bool.eq_false_iff.mpr no)
  exact (sub.run_output_eq_none_iff h .sign (sk,m)).mp miss (done CYCLE_LIMIT le_rfl)

#print axioms boot_success
#print axioms actualCover_of_boot
end
end Alias29.U2752.SignerLog.Scan.TargetStages
