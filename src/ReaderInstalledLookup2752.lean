import ReaderInstalledRoute2752

/-! Recover the numeric comparison on the fixed routed table.
ReaderInstalledProducer2752 §16. -/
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

variable (w : Trial Empty) (m : Message) (get : Lookup)

def Projected : Prop :=
  ∀ (x : Paid), x.sk = w.sk → x.m = m → x.h = w.h → w.kept x.p →
    ∀ d v u z a b s t i y (r : Retained x d v z s i),
      ReturnedOffer x s i → Arrived x.entry x.h i →
      KeptHead r → Front x d v y u z a b → Launch x d v → Held a b s t →
      ∃ data, get x.p (ticket x) = some data ∧ Aligned r data ∧
        SavedLink (data.row x.roots x.p) x.h s

theorem numeric {pair : Node × Node}
    (scan : evalWithAnswerFn w.h (Top.root Top.scanFull w.sk) = some pair)
    (projection : Projected w m get) : NumericRows w (table pair w.kept get) m := by
  intro x sk msg hash live d v u z a b s t i y r out here head f l k
  obtain ⟨data,hit,agree,link⟩ :=
    projection x sk msg hash live d v u z a b s t i y r out here head f l k
  have top := x.top
  rw [sk,hash] at top
  have same : x.roots = pair := Option.some.inj (top.symm.trans scan)
  subst pair
  exact ⟨data.row x.roots x.p,routed live hit,sources r agree,link⟩

#print axioms numeric
end Routed
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
