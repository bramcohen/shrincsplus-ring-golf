import SignLogCapFrame2752
import SignLogChoicePair2752
import SignLogOwnerChoice2752
import SignLogIndexedRetry2752
import SignLogIndexedStopped2752

/-! Use the successful and failed halves of the same HT2 comparison.
See docs/reduction/SignLogIndexedCover2752.md. -/
namespace Alias29.U2752.LogCap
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
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def ComparedVisit (h : Hash) (w : MachineState) (T : Stages ℕ Unit) (p : Place) (b : ℕ) : Prop :=
  (T.outcome h p = .inr () → Succeeds image h w b) ∧ Agreement h w T p b ∧
  ∀ f, T.outcome h p = .inl f → HasCounts (runPrefix h w f).1

def SelectedPaths (entry tree v : MachineState) (h : Hash) (mark : Mark) : Prop :=
  ∀ fs i j old, ScanAt entry tree h mark fs i j old → ∀ p t,
    selectPhys mark fs (answer entry h i) = some p → Paying old t i (answer entry h i) p →
    let T := (program v).S (saltAt entry h i) (answer entry h i)
    Reached h T p ∧ ∃ decoded w a b, ExitLink image h t w a ∧
      Request extra old decoded p (2^25-(i+1)) (26-(j+1)) .ht2 w ∧
      ComparedVisit h w T p b ∧ a+b+5 ≤ 2839000000

theorem SelectedPaths.paid {sk : SecretKey} {m : Message} {tree v : MachineState}
    {h : Hash} {mark : Mark} (paths : SelectedPaths (tailEntry sk m) tree v h mark)
    (front : Started sk m h v) :
    PaidProgress (tailEntry sk m) tree h mark (visit sk m) := by
  intro fs i j old scan p t sel pay
  obtain ⟨clean,decoded,w,a,b,start,req,⟨yes,agree,counts⟩,room⟩ :=
    paths fs i j old scan p t sel pay
  rw [front.visit_eq clean,AddressStages.visit,Stages.compose_eval]
  cases ev : ((program v).S (saltAt (tailEntry sk m) h i)
      (answer (tailEntry sk m) h i)).outcome h p with
  | inl f => exact retry_progress scan req start agree ev (counts f ev) room
  | inr val =>
    cases val
    change Succeeds image h t 2839000000
    exact start.success (yes ev) (by omega)

#print axioms SelectedPaths.paid
end
end Alias29.U2752.LogCap
