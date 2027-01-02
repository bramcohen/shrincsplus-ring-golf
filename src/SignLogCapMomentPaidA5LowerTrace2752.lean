import SignLogLowerReturnDone2752
import SignLogCapMomentPaidHTBodyTrace2752

/-! The physical report reached by the paired A5 lower run.
See docs/reduction/SharedPaidA5LowerTrace2752.md. -/

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Contest.SaltWire (message)
open Alias29.U2752.LogCap (permitted_off_message)
open Alias29.U2752.LogCap.Price (TimedCalls)
open Alias29.U2752.Signer.Scan (retryExtra)
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Alias29.U2752.Signer.Scan.Attached.Route (Report)
open Alias29.U2752.Signer.Scan.Attached.Route.LowerCall (Preserved)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 3500000

/-- The physical report, matched outcomes, and permissions share one raw trace. -/
theorem a5_report_timed {x : Paid} {d w u s : MachineState} {l : Layer} {y : ℕ}
    (launch : Launch x d w) (entry : Entry x d w l y u s) (f : Hash) :
    ∃ (t : MachineState) (qs : List Query), Report retryExtra x.p l s t ∧
      Preserved s t ∧ BankFrom x.old t ∧ AlignedAt f x l y s t qs ∧
      TimedCalls f image s t qs ∧ (∀ q ∈ qs, q ∉ Set.range (message x.entry)) := by
  obtain ⟨t,_,qs,path,reads,_,report,frame,bank,allowed,aligned⟩ :=
    lowerReturns x d w l y u s launch entry f
  exact ⟨t,qs,report,frame,bank,aligned,TimedCalls.of_stopped path reads,
    fun q hq => permitted_off_message (allowed q hq) x.entry⟩

#print axioms a5_report_timed

end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
