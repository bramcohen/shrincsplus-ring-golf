import SignLogRetainedDispatch2752

/-! See SignLogRetainedIssue2752.md. -/
namespace Alias29.U2752.LogCap
open SignerLog.Scan.TargetStages.Retry.A5 (ScanKept TopBank BankFrom SelectedKept)
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open SignerLog (image)
open SignerLog.CapIssue (KeptReady refusalKept)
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

theorem retryRecorded (scan : ScanAt entry tree h mark fs i j old)
    (req : Request extra old decoded p (2^25-(i+1)) (26-(j+1)) .ht2 w)
    (agree : Agreement h w T p b)
    (bad : T.outcome h p = .inl f) (tab : HasCounts (runPrefix h w f).1)
    (bank : BankFrom tree (runPrefix h w f).1) :
    Issued.Path h image True (ScanKept entry tree h mark ((p,f)::fs) (i+1) (j+1)) (runPrefix h w f).1 := by
  obtain ⟨cost,pc,fr,path⟩ := reached_end agree bad
  have live := scan.live
  unfold Active at live
  refine SignerLog.CapIssue.refusalRecorded installed bank scan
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

theorem retryIssued (scan : ScanAt entry tree h mark fs i j old)
    (req : Request extra old decoded p (2^25-(i+1)) (26-(j+1)) .ht2 w)
    (agree : Agreement h w T p b)
    (bad : T.outcome h p = .inl f) (tab : HasCounts (runPrefix h w f).1)
    (bank : BankFrom tree (runPrefix h w f).1) :
    Issued.Path h image True (KeptReady entry tree h mark (i+1) (j+1)) (runPrefix h w f).1 := by
  exact (retryRecorded scan req agree bad tab bank).bind
    fun _ next => .next ⟨(p,f)::fs,next⟩

#print axioms retryRecorded
#print axioms retryIssued
end Alias29.U2752.LogCap
