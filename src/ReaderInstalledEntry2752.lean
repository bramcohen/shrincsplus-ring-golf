import ReaderInstalledSaved2752
import ReaderInstalledLookup2752

/-! Read saved values from the seek entry and the upper records.
ReaderInstalledProducer2752 §18. -/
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

theorem entrySaved {x : Paid} {d v u z a b s t i : MachineState} {y : ℕ}
    {r : Retained x d v z s i} (head : KeptHead r) (f : Front x d v y u z a b)
    (k : Held a b s t) (j : ℕ) (hj : OwnerFinish.Reads.savedSlot j) :
    triple s.mem j = savedValue (x := x) r.pr b j := by
  unfold OwnerFinish.Reads.savedSlot at hj
  unfold savedValue
  split
  · exact (f.lowSaved k j (by omega) (by omega) (by omega)).symm
  split
  · have eq := head.fixedMark .ht0 (j-69) (by simp only [Attached.count]; omega)
    rw [show fieldOf .ht0 + (j-69) = j by simp only [fieldOf]; omega] at eq
    exact eq
  split
  · have eq := head.fixedMark .ht1 (j-91) (by simp only [Attached.count]; omega)
    rw [show fieldOf .ht1 + (j-91) = j by simp only [fieldOf]; omega] at eq
    exact eq
  · have eq := head.fixedMark .ht2 (j-112) (by simp only [Attached.count]; omega)
    rw [show fieldOf .ht2 + (j-112) = j by simp only [fieldOf]; omega] at eq
    exact eq

variable (w : Trial Empty) (m : Message) (get : Lookup)

def EntryValues : Prop :=
  ∀ (x : Paid), x.sk = w.sk → x.m = m → x.h = w.h → w.kept x.p →
    ∀ d v u z a b s t i y (r : Retained x d v z s i),
      ReturnedOffer x s i → Arrived x.entry x.h i →
      KeptHead r → Front x d v y u z a b → Launch x d v → Held a b s t →
      ∃ data, get x.p (ticket x) = some data ∧ Aligned r data ∧
        ∀ j hj, data.saved j hj = (savedValue (x := x) r.pr b j).toNat

theorem projectedOfEntry (data : EntryValues w m get) : Projected w m get := by
  intro x sk msg hash live d v u z a b s t i y r out here head f l k
  obtain ⟨vals,hit,align,read⟩ := data x sk msg hash live d v u z a b s t i y r out here head f l k
  refine ⟨vals,hit,align,(out.savedIff (vals.row x.roots x.p) rfl).mpr ?_⟩
  intro j hj
  rw [entrySaved head f k j hj]
  exact read j hj

#print axioms entrySaved
#print axioms projectedOfEntry
end Routed
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
