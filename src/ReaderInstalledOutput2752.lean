import ReaderInstalledSplit2752
import ReaderFieldsRows2752

/-! One retained output handles every reached caller. ReaderInstalledProducer2752 §8. -/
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

def issuedKey (m : Message) (z : Signature size) : TicketRow.Key :=
  let r := Signer.IssueWire.wire.salt z
  (r,(w.h (Issued.SplitSalt.ask m r)).toFin)

def OutputRows (rows : TicketRow.Table) (m : Message) : Prop :=
  ∀ z, evalWithAnswerFn w.h (programs .sign (w.sk,m)) = some z →
    w.kept (w.place m z) →
    ∀ T, Arrived (tailEntry w.sk m) w.h T → Issued.Halt im T →
      readOutput sub.sizes sub.layout .sign T = z →
        Visit rows (issuedKey w m z) T

theorem fieldsOfOutput (b : PanelData w)
    (es : History size) (m : Message) (rel : K × Coord → Bool)
    (rows : TicketRow.Table) (base : Panel size K)
    (panel : b.panel = TicketRow.panel rows base)
    {pair tree} (d : w.InstalledAt b m pair tree)
    (visits : OutputRows w rows m) {z : Signature size}
    (out : evalWithAnswerFn w.h (programs .sign (w.sk,m)) = some z)
    (kept : w.kept (w.place m z)) :
    w.FieldsAtReturn b es m rel d.plan := by
  obtain ⟨T,_,_,_,run,halt,buf,_,_⟩ := from_result physicalBootGoal out
  have visit := visits z out kept T run halt buf
  intro x _ _ _ _ _ s t _ here f _
  have hi : x.i < 2^25 := by have := x.scan.live.2; omega
  obtain ⟨_,_,_,_,salt⟩ := from_offer run halt here f
  rw [buf] at salt
  have keyEq : issuedKey w m z = (b.d.line (b.r m) x.i,d.plan.scan.answer x.i) := by
    apply Prod.ext
    · exact salt
    · change (w.h (Issued.SplitSalt.ask m (Signer.IssueWire.wire.salt z))).toFin = _
      rw [salt,b.frame m x.i hi] <;> rfl
  rw [keyEq] at visit
  apply (fields_iff run halt here f _).mpr
  rw [panel]
  exact visit.result

#print axioms fieldsOfOutput
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
