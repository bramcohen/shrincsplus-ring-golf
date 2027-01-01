import ReaderInstalledFill2752
import ReaderInstalledUpperMarks2752

/-! See ReaderInstalledProducer2752 §38. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open CappedWriter (Trial size programs PanelData)
open Channel Channel.Live
open ReaderService (TicketRow Panel)
open _root_.Alias29.U2752
open _root_.Alias29.U2752.SignerLog (sub)
open _root_.Alias29.U2752.LogCap (tailEntry)
open _root_.Alias29.U2752.SignerLog.CapIssue (Arrived)
open _root_.Alias29.U2752.SignerLog.CapIssue.Writer
open _root_.Alias29.U2752.SignerLog.History (im)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Paid ReturnedOffer paidSplit Visit)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages (S)
open _root_.Alias29.U2752.SignerLog.Reader.Replay (Passed Witness PickedOrders picked_at WinningOrder)
open _root_.Alias29.U2752.Signer.TopTokens (mark)
open _root_.Alias29.Images.FieldTree (Node)
open _root_.Alias29.Contest
open Uniform2752.Digest (Place pick)
open Uniform2752.Digest.Payment (held read_pick)
open Uniform2752.GiveUp.Phys (selectPhys_some)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
noncomputable section
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
  (Retained KeptHead Front Launch Held SavedLink)
open _root_.Alias29.U2752.Verifier.Descriptors (profileIndex)
open _root_.Alias29.U2752.Signer.Scan
open _root_.Alias29.U2752.Signer.Scan.PathWire (profile observed)
open _root_.Alias29.U2752.Signer.Scan.PathWire.Selected (Opp)
open scoped Classical
namespace Routed
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (savedValue)
open _root_.Alias29.U2752.Signer.PackValue (triple)
open Attached.Route.HeadTrail (fieldOf)

open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (UpperMarks AlignedUpper)

structure Parts where
  upper : UpperMarks
  left : ℕ
  right : ℕ
  bank : Fin 21 → ℕ
  nonce : Fin 4 → ℕ
  ring : ℕ
  leaf : Fin 4 → ℕ
  siblings : Opp

def Parts.values (p : Parts) : Values where
  saved j _ := if j < 69 then 0
    else if j < 91 then p.upper.field .ht0 (j-69)
    else if j < 112 then p.upper.field .ht1 (j-91)
    else p.upper.field .ht2 (j-112)
  left := p.left
  right := p.right
  bank := p.bank
  nonce := p.nonce
  ring := p.ring
  leaf := p.leaf
  siblings := p.siblings

variable {x : Paid} {d v z s i : MachineState} {U₀ : Loc → Lab}

theorem Parts.upperRead (part : Parts) {r : Retained x d v z s i} (head : KeptHead r)
    (upper : ∀ l, AlignedUpper part.upper l (r.pr.first (Attached.lower l)))
    (j : ℕ) (hj : OwnerFinish.Reads.savedSlot j) (high : 48 ≤ j) :
    part.values.saved j hj = (triple s.mem j).toNat := by
  have read (l : Attached.Layer) (n : ℕ) (hn : n < Attached.count l) :
      part.upper.field l n = (triple s.mem (fieldOf l + n)).toNat := by
    rw [head.fixedMark l n hn]
    exact (upper l).read n hn
  unfold OwnerFinish.Reads.savedSlot at hj
  simp only [Parts.values,if_neg (show ¬ j < 69 by omega)]
  split
  · rw [read .ht0 (j-69) (by simp only [Attached.count]; omega),
      show fieldOf .ht0 + (j-69) = j by simp only [fieldOf]; omega]
  split
  · rw [read .ht1 (j-91) (by simp only [Attached.count]; omega),
      show fieldOf .ht1 + (j-91) = j by simp only [fieldOf]; omega]
  · rw [read .ht2 (j-112) (by simp only [Attached.count]; omega),
      show fieldOf .ht2 + (j-112) = j by simp only [fieldOf]; omega]

abbrev Supply := Uniform2752.Digest.Place → TicketRow.Key → Option Parts

def assemble (u : Loc → Lab) (get : Supply) : Lookup :=
  fillLow u (fun p q => (get p q).map Parts.values)

theorem assemble_hit {get : Supply} {part : Parts}
    (hit : get x.p (ticket x) = some part)
    (out : ReturnedOffer x s i) (r : Retained x d v z s i) (head : KeptHead r)
    (log : LoggedAt x s) (g : Genuine x.h x.sk U₀)
    (agree : Aligned r part.values)
    (upper : ∀ l, AlignedUpper part.upper l (r.pr.first (Attached.lower l))) :
    ∃ data, assemble U₀ get x.p (ticket x) = some data ∧ Aligned r data ∧
      SavedLink (data.row x.roots x.p) x.h s := by
  refine ⟨part.values.fillLow U₀ r.a,?_,agree.fillLow,
    log.link out r g part.values (part.upperRead head upper)⟩
  unfold assemble
  apply fillLow_hit r
  rw [hit]
  <;> rfl

#print axioms Parts.upperRead
#print axioms assemble_hit
end Routed
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
