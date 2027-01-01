import ReaderFieldsAgreement2752
import ReaderFieldsOffered2752

/-! Substitute the common panel at the exact retained trial call.
See R9aFields2752, final section. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.CappedWriter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open _root_.Alias29.Contest
open _root_.Alias29.U2752.LogCap (tailEntry)
open _root_.Alias29.U2752.SignerLog.CapIssue (Arrived)
open _root_.Alias29.U2752.SignerLog.CapIssue.Writer (returned)
open _root_.Alias29.U2752.SignerLog.History (im)
open _root_.Alias29.U2752.SignerLog.Reader (Plan)
open _root_.Alias29.U2752.Signer.Scan (install_of_reads)
open _root_.Alias29.U2752.Signer.Scan.OwnerFinish (Reads)
open _root_.Alias29.U2752.Signer.Scan.PathWire.Selected (Offer Opp render)
open Uniform2752.Digest (Place)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.Alias29.External.Projection (opening)
open ReaderService (CallArgs Panel record)
open LogStep (currentView)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
noncomputable section
namespace Trial

theorem offered_of_install {K J : Type} (w : Trial K) (b : PanelData w)
    (es : History size) (m : Message) (rel : K × Coord → Bool)
    (a : Plan) (i : ℕ) (p : Place)
    (c : J → CallArgs K) (T : J → MachineState) (base : Panel size K)
    (k : J → Fin 4) (v : J → Reads) (o : J → Opp)
    (bind : ∀ j, render (k j) (v j).array (o j) = returned (T j))
    (agree : ∀ j l, c j = c l →
      k j = k l ∧ (v j).Agree (v l) ∧ ∀ n, (o j).val n = (o l).val n)
    (panel : b.panel = CallArgs.install c T base)
    (j : J) (run : Arrived (tailEntry w.sk m) w.h (T j))
    (halt : _root_.Alias29.U2752.Issued.Halt im (T j))
    (here : a.retained p = true → c j =
      ⟨es.map (record (opening b.d b.r b.H)),m,currentView w.p w.x es m rel,
        some (b.d.line (b.r m) i,a.scan.answer i)⟩)
    {s y : MachineState} {profile : Fin 4} {row : ℕ}
    (f : Offer s y profile row w.h (b.d.line (b.r m) i))
    (atY : Arrived (tailEntry w.sk m) w.h y) : w.Offered b es m rel a i p := by
  refine (w.offered_iff b es m rel a i p run halt).mpr ⟨⟨s,y,profile,row,f,atY⟩,?_⟩
  intro on
  have h := install_of_reads c T base k v o bind agree j
  rw [here on,← panel] at h
  exact h

#print axioms offered_of_install
end Trial
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.CappedWriter
