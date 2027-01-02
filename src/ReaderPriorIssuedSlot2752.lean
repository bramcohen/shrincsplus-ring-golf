import ReaderSeededRelocation2752
import ReaderReceiptBytesAssembly2752

/-! A prior issued receipt cannot read the still hidden lower slot. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
open ShrincsGolf OracleComp Uniform2754.Compiler
open CappedWriter (Trial size)
open Short2755.Primary.RootGame.FitsCert (P)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open Uniform2754.Menu.Transport.QueueSite (Loc)
open Uniform2754.Calls.Wire (widen)
open Physical (packed)
open ReturnChoice.Source (Receipt)
open Uniform2752.Reader.ConcreteKernel.InstalledPosterior (issuedAcceptedLowSlot_update)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count (lowSlot)
open scoped Classical
noncomputable section
set_option autoImplicit false

theorem prior_issued_receipt_low_slot {V : Type} {s : ReturnChoice.Source V}
    {w : Trial Empty} {m : Message} {z : Signature size} {receipt : Receipt}
    (atReceipt : receipt.At s w m (issuedKey w m z) z)
    (H : Hash) (es : History size) (profile : P → Fin 3) (cap : ℕ → ℕ)
    (i : ℕ) (loc : Loc) (u : Loc → Lab) (value : Lab)
    (range : i = 1 ∨ 4 ≤ i ∧ i < 48)
    (point : w.P = point2752)
    (seen : Event.issue m (some z) ∈ es)
    (agree : H (_root_.Alias29.U2752.Issued.SplitSalt.ask m
      (_root_.Alias29.U2752.Signer.IssueWire.wire.salt z)) =
      w.h (_root_.Alias29.U2752.Issued.SplitSalt.ask m
        (_root_.Alias29.U2752.Signer.IssueWire.wire.salt z)))
    (depth : _root_.Alias29.U2752.Verifier.Forward.depth receipt.r.a =
      4 + (profile receipt.x.p).val)
    (hidden : available point2752 H profile cap es loc = false) :
    lowSlot receipt.r.a (widen (packed receipt.x.p)) u i =
      lowSlot receipt.r.a (widen (packed receipt.x.p)) (Function.update u loc value) i := by
  have ticket := issued_ticket_of_receipt atReceipt H es point seen agree
  exact issuedAcceptedLowSlot_update receipt.r.a receipt.x.p H es profile cap i loc u value
    range depth ticket hidden

#print axioms prior_issued_receipt_low_slot
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
