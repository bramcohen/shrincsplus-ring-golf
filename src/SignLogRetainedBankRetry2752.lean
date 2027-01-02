import SignLogRetainedRetryFrame2752
import SignLogRetainedBankSelected2752
import SignLogA5Retry2752

/-! The selected visit supplies paid progress for the retained scan. -/
namespace Alias29.U2752.LogCap
open SignerLog.Scan.TargetStages.Retry.A5 (ScanKept TopBank BankFrom SelectedKept)
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open SignerLog (image)
open SignerLog.Scan (ExitLink Succeeds)
open SignerLog.Scan.TargetStages (Started Reached visit program)
open SignerLog.Scan.TargetStages.Retry (Agreement runPrefix)
open Signer.Scan (Paying)
open Signer.Scan.Attached.Route (Request)
open Uniform2752.GiveUp.Phys (selectPhys)
open Uniform2752.Digest (Mark Place)
open Uniform2752.Loop (History)
open Uniform2752.SignRows (AddressStages Stages)
noncomputable section
set_option autoImplicit false
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem paidOfSelectedKept {sk : SecretKey} {m : Message} {tree v : MachineState}
    {h : Hash} {mark : Mark} (paths : SelectedKept (tailEntry sk m) tree v h mark)
    (front : Started sk m h v) :
    PaidProgressKept (tailEntry sk m) tree h mark (visit sk m) := by
  intro fs i j old scan p t sel pay
  obtain ⟨clean,decoded,w,a,b,start,req,⟨yes,agree,counts⟩,room,bank⟩ :=
    paths fs i j old scan p t sel pay
  rw [front.visit_eq clean,AddressStages.visit,Stages.compose_eval]
  cases ev : ((program v).S (saltAt (tailEntry sk m) h i)
      (answer (tailEntry sk m) h i)).outcome h p with
  | inl f => exact retryProgressKept scan.1 req start agree ev (counts f ev) (bank f ev) room
  | inr val =>
    cases val
    change Succeeds image h t 2839000000
    exact start.success (yes ev) (by omega)

#print axioms paidOfSelectedKept
end
end Alias29.U2752.LogCap
