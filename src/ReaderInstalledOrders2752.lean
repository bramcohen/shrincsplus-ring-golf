import ReaderInstalledEvidence2752
import R9aOrders2752

/-! Use only one successful owner ordering per kept place.
ReaderInstalledProducer2752 §14. -/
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

variable (w : Trial Empty) (m : Message) (pair : Node × Node)

def OrderAt (p : Uniform2752.Digest.Place) : Prop :=
  Passed (S w.sk m 0 0) w.h p ∧
  ∃ sa a, pick (mark pair) a = some p ∧ WinningOrder w.sk m w.h p sa a

theorem orderOfPicked (orders : PickedOrders w.sk m (mark pair) w.h (held w.kept))
    (p : Uniform2752.Digest.Place) (live : w.kept p) : OrderAt w m pair p := by
  have on : held w.kept p = true := by simp [held,live]
  obtain ⟨a,hit⟩ := picked_at (mark pair) p
  exact ⟨orders.upper p on,0,a,hit,orders.orders p on 0 a hit⟩

theorem orderWitness (orders : ∀ p, w.kept p → OrderAt w m pair p)
    (p : Uniform2752.Digest.Place) (live : w.kept p) : ∃ t, Witness w.sk m (mark pair) w.h p t := by
  obtain ⟨pass,sa,a,hit,win⟩ := orders p live
  exact ⟨(sa,a),hit,win.successful pass⟩

#print axioms orderOfPicked
#print axioms orderWitness
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
