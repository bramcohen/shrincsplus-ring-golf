import SignLogIndexedLaunch2752
import SignLogIndexedChoice2752

/-! Reduce paid paths to reached requests at HT2.
See docs/reduction/SignLogIndexedCover2752.md. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps)
open Signer.Scan (Paying)
open Signer.Scan.Attached.Route (Request)
open SignerLog.Scan (ExitLink)
open SignerLog.Scan.TargetStages (Reached program)
open Uniform2752.GiveUp.Phys (selectPhys)
open Uniform2752.Digest (Mark)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def AtRequest (entry tree v : MachineState) (h : Hash) (mark : Mark) : Prop :=
  ∀ fs i j old, ScanAt entry tree h mark fs i j old → ∀ p t,
    selectPhys mark fs (answer entry h i) = some p → Paying old t i (answer entry h i) p →
    ∀ decoded w z c, Steps SignerLog.image t z c w → z ≤ 5833 → c ≤ 6058 →
      Request extra old decoded p (2^25-(i+1)) (26-(j+1)) .ht2 w → HasCounts w →
      let T := (program v).S (saltAt entry h i) (answer entry h i)
      Reached h T p ∧ ComparedVisit h w T p 2794000000

theorem AtRequest.selected {sk : SecretKey} {m : Message} {tree v : MachineState}
    {h : Hash} {mark : Mark} (body : AtRequest (tailEntry sk m) tree v h mark) :
    SelectedPaths (tailEntry sk m) tree v h mark := by
  intro fs i j old d p t sel pay
  obtain ⟨u,w,z,c,run,steps,cycles,req,tab⟩ := d.launch (sk,m) rfl sel pay
  obtain ⟨clean,compared⟩ := body fs i j old d p t sel pay u w z c run steps cycles req tab
  exact ⟨clean,u,w,z,2794000000,ExitLink.steps run,req,compared,by omega⟩

#print axioms AtRequest.selected
end
end Alias29.U2752.LogCap
