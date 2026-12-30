import ReaderFieldsVisit2752
import ReaderFieldsOffered2752

/-! Specialize R9aFields2752 to the actual panel call. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.CappedWriter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open _root_.Alias29.Contest
open _root_.Alias29.U2752.LogCap (tailEntry)
open _root_.Alias29.U2752.SignerLog.CapIssue (Arrived)
open _root_.Alias29.U2752.SignerLog.CapIssue.Writer (returned fields_iff)
open _root_.Alias29.U2752.SignerLog.History (im)
open _root_.Alias29.U2752.SignerLog.Reader (Plan)
open _root_.Alias29.U2752.Signer.Scan.PathWire.Selected (Offer)
open Uniform2752.Digest (Place)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.Alias29.External.Projection (opening)
open ReaderService (record)
open LogStep (currentView)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
noncomputable section
namespace Trial
open ReaderService (TicketRow Panel)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Visit)
open _root_.Alias29.U2752.SignerLog.CapIssue.Writer (Payments)

variable {K : Type} (w : Trial K) (b : PanelData w)
    (es : History size) (m : Message) (rel : K × Coord → Bool)
    (a : Plan) (rows : TicketRow.Table)

def recorded (T : MachineState) (i : ℕ) (p : Place) : Prop :=
  (∃ s y k r, Offer s y k r w.h (b.d.line (b.r m) i) ∧
    Arrived (tailEntry w.sk m) w.h y) ∧
  (a.retained p = true → Visit rows (b.d.line (b.r m) i,a.scan.answer i) T)

theorem offered_of_row (base : Panel size K) (panel : b.panel = TicketRow.panel rows base)
    {T : MachineState} (run : Arrived (tailEntry w.sk m) w.h T)
    (halt : _root_.Alias29.U2752.Issued.Halt im T) {i : ℕ} {p : Place}
    (visit : w.recorded b m a rows T i p) : w.Offered b es m rel a i p := by
  refine (w.offered_iff b es m rel a i p run halt).mpr ⟨visit.1,?_⟩
  intro on
  unfold panelCall
  rw [panel]
  exact (visit.2 on).result

theorem payments_of_rows (base : Panel size K) (panel : b.panel = TicketRow.panel rows base)
    {T tree : MachineState} (run : Arrived (tailEntry w.sk m) w.h T)
    (halt : _root_.Alias29.U2752.Issued.Halt im T)
    (paid : Payments (tailEntry w.sk m) tree T w.h a (w.recorded b m a rows T)) :
    Payments (tailEntry w.sk m) tree T w.h a (w.Offered b es m rel a) := by
  intro i j fs s arr atS p sel u pay n c steps cost finish
  exact (paid i j fs s arr atS p sel u pay n c steps cost finish).imp_right
    (w.offered_of_row b es m rel a rows base panel run halt)

#print axioms offered_of_row
#print axioms payments_of_rows
end Trial
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.CappedWriter
