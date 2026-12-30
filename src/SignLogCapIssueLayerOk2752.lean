import SignLogCapIssueLayer2752
import SignLogCapIssueExits2752
import SignLogCapLowerRows2752

/-! On the given trace to a successful halt from the paying state u, with no cut reached
from u, every HT report has tag one. A zero tag reaches the cut through the failure log
(`Back.zero_reaches`), and a four tag rejects (`four_path`), which `halt_post` excludes.
So each layer hands off to the following checkpoint, keeping both arrivals. -/
namespace Alias29.U2752.SignerLog.CapIssue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.Signer.Scan
open Attached (Layer Handoff)
open Attached.Route (Request Report Following SameSalt)
open SignerLog.Scan.Offers (SearchAfter)
open Uniform2752.Digest (Place Mark)
open OracleComp
open Uniform2752.Loop (History)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

variable {z tree old decoded u s T : MachineState} {h : Hash} {mark : Mark}
    {fs : History Place} {i j : ℕ} {p : Place} {l : Layer}

private theorem arrived_trans {x y w : MachineState} (a : Arrived x h y) (b : Arrived y h w) :
    Arrived x h w :=
  Issued.Path.bind a fun _ e => by subst e; exact b

theorem layer_ok (d : LogCap.ScanAt z tree h mark fs i j old)
    (w : LogCap.Windows SignerLog.image)
    (past : Arrived u h s) (run : Arrived s h T) (halt : Issued.Halt SignerLog.History.im T)
    (no : ¬ Reaches u h (LogCap.Cut (LogCap.Ready z tree h mark) (i+1) (j+1)))
    (req : Request LogCap.extra old decoded p (2^25-(i+1)) (26-(j+1)) l s)
    (tab : allCounts (Bitmap.mem s)) (search : SearchAfter h p l s) :
    ∃ t v pairs, Report LogCap.extra p l s t ∧ t.getReg .x10 = 1 ∧ allCounts (Bitmap.mem t) ∧
      Handoff l (Attached.Route.row p l) (Attached.Route.cursor p l) pairs t v ∧
      Following LogCap.extra old decoded p (2^25-(i+1)) (26-(j+1)) l v ∧
      Arrived u h v ∧ Arrived v h T ∧ SameSalt s v := by
  obtain ⟨t,arr,out,counts,salt,next⟩ := layer_next req tab search
  have here : Arrived t h T := Arrived.peel arr run halt
  rcases out.tag with one|zero|four
  · obtain ⟨v,k,c,pairs,steps,hand,fol⟩ := next one
    have step : Arrived t h v := .steps steps (.next rfl)
    exact ⟨t,v,pairs,out,one,counts,hand,fol,arrived_trans (arrived_trans past arr) step,
      peel_steps here halt steps,salt.trans (SameSalt.lower hand)⟩
  · have back := LogCap.lower_back d req out counts
    obtain ⟨e,reach,cut⟩ := back.zero_reaches w zero
    exact absurd ⟨e,arrived_trans (arrived_trans past arr) reach,cut⟩ no
  · have back := LogCap.lower_back d req out counts
    have rej : Issued.Path h SignerLog.image True (fun _ => False) t :=
      LogCap.four_path (LogCap.lowerRow l) back.pc four
    exact (Arrived.halt_post here halt rej fun _ f => f.elim).elim

#print axioms layer_ok
end Alias29.U2752.SignerLog.CapIssue
