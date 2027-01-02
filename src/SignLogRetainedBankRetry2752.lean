import SignLogRetainedBankFuel2752
import SignLogA5Retry2752

/-! See SignLogRetainedBankFrom2752.md. -/
namespace Alias29.U2752.LogCap
open SignerLog.Scan.TargetStages.Retry.A5 (ScanKept TopBank BankFrom SelectedKept)
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open SignerLog (image)
open SignerLog.Scan (ExitLink SavedFor RetryFrame failurePC packed_pos Both)
open SignerLog.Scan.TargetStages.Retry (Agreement Ends runPrefix)
open Signer.Scan.Attached.Route (Request)
open Uniform2752.Digest (Mark Place)
open Uniform2752.Loop (History)
open Uniform2752.SignRows (Stages)
open Uniform2754.Calls.Digest (Stage)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {entry tree old decoded t w u : MachineState} {h : Hash} {mark : Mark}
    {fs : History Place} {i j a b : ℕ} {p : Place} {f : Stage} {T : Stages ℕ Unit}

theorem retryProgressKept (scan : ScanAt entry tree h mark fs i j old)
    (req : Request extra old decoded p (2^25-(i+1)) (26-(j+1)) .ht2 w)
    (start : ExitLink image h t w a) (agree : Agreement h w T p b)
    (bad : T.outcome h p = .inl f) (tab : HasCounts (runPrefix h w f).1)
    (bank : BankFrom tree (runPrefix h w f).1) (room : a+b+5 ≤ 2839000000) : ProgressKept entry tree h mark fs i j p t (.inl f) := by
  obtain ⟨cost,pc,fr,path⟩ := reached_end agree bad
  have live := scan.live
  unfold Active at live
  have link := SignerLog.Scan.TargetStages.Retry.link h w f
  refine ProgressKept.failure bank scan ((start.trans link).weaken (by omega))
    ⟨pc,saved_stage req fr f⟩ fr.stack ?_ ?_ ?_ ?_
  · have ix := req.index (by omega)
    rw [show 2^25 - (2^25-(i+1)) = i+1 by omega] at ix
    exact (fr.mem 0x18d0 (.inr (.inr (by decide)))).trans ix
  · rw [fr.mem _ (.inr (.inr (by decide)))]
    have count := req.paid
    omega
  · apply scan.both.frame
    intro x hx
    refine (fr.mem x (.inr (.inl (.inl hx)))).trans ?_
    rcases hx with row|pair|log
    · exact req.keep x (.inr (.inl row))
    · exact req.keep x (.inr (.inr pair))
    · exact req.extra x (.inr log)
  · apply scan.carry.of_counts tab
    rintro x (retry|other)
    · exact (fr.mem x (.inl retry)).trans (req.keep x (.inl retry))
    · refine Eq.trans ?_ (req.extra x (.inl other))
      rcases other with reg|(rfl|rfl)|pack
      · exact path x reg
      · exact fr.mem _ (.inr (.inr (by decide)))
      · exact fr.mem _ (.inr (.inr (by decide)))
      · exact fr.mem _ (.inr (.inl (.inr pack)))

#print axioms retryProgressKept
end Alias29.U2752.LogCap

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
