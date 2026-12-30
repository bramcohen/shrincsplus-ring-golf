import ReaderInstalledOutput2752

/-! Only successful retained calls need a physical visit. ReaderInstalledProducer2752 §8. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open CappedWriter (Trial size programs PanelData)
open Channel Channel.Live
open ReaderService (TicketRow Panel)
open _root_.Alias29.U2752
open _root_.Alias29.U2752.SignerLog (sub)
open _root_.Alias29.U2752.LogCap (tailEntry)
open _root_.Alias29.U2752.LogCap.BootProof (physicalBootGoal)
open _root_.Alias29.U2752.SignerLog.CapIssue (Arrived)
open _root_.Alias29.U2752.SignerLog.CapIssue.Writer (from_offer from_result fields_iff)
open _root_.Alias29.U2752.SignerLog.History (im)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Visit)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
noncomputable section

variable {K : Type} (w : Trial K)

variable (b : PanelData w) (rows : TicketRow.Table) (base : Panel size K)

/-- Install and record only at the message at the active sign node. -/
def ActiveRows (i : ℕ) : Prop :=
  ∀ m k es rel, Run w.p w.tree w.x i = ((Raw.sign m k,es),rel) →
    (∃ pair tree, w.InstalledAt b m pair tree) ∧ OutputRows w rows m

theorem panelOfActive (panel : b.panel = TicketRow.panel rows base)
    {i : ℕ} (act : w.Active i) (supply : ActiveRows w b rows i)
    (m : Message) (k : Option (Signature size) → Raw size Bool)
    (es : History size) (rel : K × Coord → Bool)
    (node : Run w.p w.tree w.x i = ((Raw.sign m k,es),rel)) :
    PanelAt w b es m rel := by
  obtain ⟨z,out,kept⟩ := act m k es rel node
  obtain ⟨⟨pair,tree,d⟩,visits⟩ := supply m k es rel node
  exact ⟨pair,tree,d,fieldsOfOutput w b es m rel rows base panel d visits out kept⟩

theorem priorOfRows (panel : b.panel = TicketRow.panel rows base)
    {i : ℕ} (ag : w.Agree i) (act : w.Active i) (supply : ActiveRows w b rows i)
    (sign : IsSign w.p w.tree w.x i) : w.Agree (i+1) :=
  trialWriterB w b ag act (panelOfActive w b rows base panel act supply) sign

theorem splitOfRows (panel : b.panel = TicketRow.panel rows base)
    (input : ∀ i < w.N, w.Clear → w.Agree i → w.Active i →
      IsSign w.p w.tree w.x i → ActiveRows w b rows i) :
    SignSplitKG programs w.sk w.h w.p w.tree w.x (fun _ => 1) w.Keep w.E
      (ILaunch programs w.sk w.h w.p w.tree w.x w.N w.E w.Active w.Fits) False w.N := by
  refine signSplitKG_launch programs w.sk w.h w.p w.tree w.x w.N w.Keep w.E
    w.Active w.Fits ?_ w.fits
  intro keep gen off i hi ag sign act
  have supply := input i hi ⟨keep,gen,off⟩ ag act sign
  obtain ⟨m,k,es,rel,node⟩ := sign
  obtain ⟨z,out,kept⟩ := act m k es rel node
  obtain ⟨pair,tree,d,fields⟩ := panelOfActive w b rows base panel act supply m k es rel node
  have prep := w.preparedB b es m rel d fields
  rw [node]
  apply (LogStep.sign_step programs w.sk w.h w.p w.tree w.x m k es rel).mpr
  exact (w.replyB b es m rel physicalBootGoal prep out kept).trans out.symm

#print axioms panelOfActive
#print axioms priorOfRows
#print axioms splitOfRows
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
