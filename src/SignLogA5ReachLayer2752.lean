import SignLogA5ReachRoot2752
import SignLogCapIssueLayerOk2752

/-! One installed lower layer on the actual cut-free halt path. -/
namespace Alias29.U2752.SignerLog.CapIssue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.Signer.Scan
open Attached (Layer Handoff)
open Attached.Route (Request Report Following SameSalt)
open SignerLog.Scan.Offers (installedReport)
open Uniform2752.Digest (Place Mark)
open OracleComp
open Uniform2752.Loop (History)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

variable {z tree old decoded u s T : MachineState} {h : Hash} {mark : Mark}
    {fs : History Place} {i j : ℕ} {p : Place} {l : Layer}

private theorem joinInstalled {x y w : MachineState} (a : Arrived x h y) (b : Arrived y h w) :
    Arrived x h w :=
  Issued.Path.bind a fun _ e => by subst e; exact b

theorem installedLayer (d : LogCap.ScanAt z tree h mark fs i j old)
    (w : LogCap.Windows SignerLog.image)
    (past : Arrived u h s) (run : Arrived s h T) (halt : Issued.Halt SignerLog.History.im T)
    (no : ¬ Reaches u h (LogCap.Cut (LogCap.Ready z tree h mark) (i+1) (j+1)))
    (req : Request LogCap.extra old decoded p (2^25-(i+1)) (26-(j+1)) l s)
    (tab : allCounts (Bitmap.mem s)) :
    ∃ t v pairs, Report LogCap.extra p l s t ∧ t.getReg .x10 = 1 ∧ allCounts (Bitmap.mem t) ∧
      Handoff l (Attached.Route.row p l) (Attached.Route.cursor p l) pairs t v ∧
      Following LogCap.extra old decoded p (2^25-(i+1)) (26-(j+1)) l v ∧
      Arrived u h v ∧ Arrived v h T ∧ SameSalt s v := by
  obtain ⟨t,out,keep,counts,span⟩ := installedReport h req tab
  obtain ⟨_,_,pre,_,_⟩ := span.path
  have arr := arrived_of_prefix pre
  have salt : SameSalt s t := by
    refine ⟨keep _ ?_,keep _ ?_⟩ <;> exact .inr (.inr (.inl (by decide)))
  have here : Arrived t h T := Arrived.peel arr run halt
  rcases out.tag with one|zero|four
  · obtain ⟨v,k,c,pairs,steps,_,_,hand,fol,_⟩ := SignerLog.Scan.PathWindow.report req out one
    have step : Arrived t h v := .steps steps (.next rfl)
    exact ⟨t,v,pairs,out,one,counts,hand,fol,joinInstalled (joinInstalled past arr) step,
      peel_steps here halt steps,salt.trans (SameSalt.lower hand)⟩
  · have back := LogCap.lower_back d req out counts
    obtain ⟨e,reach,cut⟩ := back.zero_reaches w zero
    exact absurd ⟨e,joinInstalled (joinInstalled past arr) reach,cut⟩ no
  · have back := LogCap.lower_back d req out counts
    have rej : Issued.Path h SignerLog.image True (fun _ => False) t :=
      LogCap.four_path (LogCap.lowerRow l) back.pc four
    exact (Arrived.halt_post here halt rej fun _ f => f.elim).elim

#print axioms installedLayer
end Alias29.U2752.SignerLog.CapIssue
