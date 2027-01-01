import ReaderFieldsRetained2752
import ReaderWriterActive2752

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
variable {K : Type} (w : Trial K) (b : PanelData w)
    (es : History size) (m : Message) (rel : K × Coord → Bool)
    (a : Plan) (i : ℕ)

def panelCall :=
  b.panel.payload (es.map (record (opening b.d b.r b.H))) m
    (currentView w.p w.x es m rel) (some (b.d.line (b.r m) i,a.scan.answer i))

theorem offered_iff (p : Place) {T : MachineState}
    (run : Arrived (tailEntry w.sk m) w.h T) (halt : _root_.Alias29.U2752.Issued.Halt im T) :
    w.Offered b es m rel a i p ↔
      (∃ s y k r, Offer s y k r w.h (b.d.line (b.r m) i) ∧
        Arrived (tailEntry w.sk m) w.h y) ∧
      (a.retained p = true → w.panelCall b es m rel a i = returned T) := by
  constructor
  · rintro ⟨s,y,k,r,f,atY,all⟩
    exact ⟨⟨s,y,k,r,f,atY⟩,fun on => (fields_iff run halt atY f _).mp (all on)⟩
  · rintro ⟨⟨s,y,k,r,f,atY⟩,eq⟩
    exact ⟨s,y,k,r,f,atY,fun on => (fields_iff run halt atY f _).mpr (eq on)⟩

theorem payments_of_buffers {T tree : MachineState}
    (run : Arrived (tailEntry w.sk m) w.h T) (halt : _root_.Alias29.U2752.Issued.Halt im T)
    (payments : _root_.Alias29.U2752.SignerLog.CapIssue.Writer.Payments
      (tailEntry w.sk m) tree T w.h a (fun j p =>
        (∃ s y k r, Offer s y k r w.h (b.d.line (b.r m) j) ∧
          Arrived (tailEntry w.sk m) w.h y) ∧
        (a.retained p = true → w.panelCall b es m rel a j = returned T))) :
    _root_.Alias29.U2752.SignerLog.CapIssue.Writer.Payments
      (tailEntry w.sk m) tree T w.h a (w.Offered b es m rel a) := by
  have eq := funext fun j => funext fun p =>
    propext (w.offered_iff b es m rel a j p run halt)
  rw [eq]
  exact payments

#print axioms offered_iff
#print axioms payments_of_buffers
end Trial
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.CappedWriter
