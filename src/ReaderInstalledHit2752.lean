import ReaderInstalledPaid2752
import SignLogRetainedWords2752

/-! The comparison to the ticket table uses no terminal state.
ReaderInstalledProducer2752 §15. -/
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

def TraceHead (x : Paid) (s i : MachineState) : Prop :=
  ∃ (d w u z a b t : MachineState) (y : ℕ) (r : Retained x d w z s i),
    KeptHead r ∧ Front x d w y u z a b ∧ Launch x d w ∧ Held a b s t

def NumericRows (w : Trial Empty) (rows : TicketRow.Table) (m : Message) : Prop :=
  ∀ (x : Paid), x.sk = w.sk → x.m = m → x.h = w.h → w.kept x.p →
    ∀ d v u z a b s t i y (r : Retained x d v z s i),
      ReturnedOffer x s i → Arrived x.entry x.h i →
      KeptHead r → Front x d v y u z a b → Launch x d v → Held a b s t →
      let q : TicketRow.Key := (x.r,x.a.toFin)
      ∃ row, rows q = some row ∧
        row.Sources q (profileIndex r.a) r.reads r.o ∧ SavedLink row x.h s

variable (recover : ∀ x s i, ReturnedOffer x s i → TraceHead x s i)
include recover

theorem outputOfNumeric {w : Trial Empty} {b : PanelData w} {m : Message}
    {pair : Node × Node} {tree : MachineState} {rows : TicketRow.Table}
    (d : w.InstalledAt b m pair tree) (cmp : NumericRows w rows m) : OutputRows w rows m := by
  intro sig _ kept T run halt buf
  obtain ⟨x,s,i,sk,msg,hash,live,ticket,out,here,last,stop⟩ := paidHit d kept run halt buf
  obtain ⟨e,v,u,z,a,c,t,y,r,head,f,l,k⟩ := recover x s i out
  obtain ⟨row,hit,src,link⟩ := cmp x sk msg hash live e v u z a c s t i y r out here head f l k
  rw [ticket]
  exact ⟨row,x,e,v,u,z,a,c,s,t,i,y,r,hit,head,f,l,k,x.rootWords,last,stop,here,src,link⟩

#print axioms outputOfNumeric
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
