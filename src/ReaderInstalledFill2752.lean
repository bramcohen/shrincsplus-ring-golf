import ReaderInstalledEntry2752
import ReaderInstalledPaidLow2752

/-! See ReaderInstalledProducer2752 §36. -/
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

open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (ForwardStored)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.RowRead (lowNumber)
open Uniform2752.Digest (Accepted)

def Values.fillLow (v : Values) (u : Loc → Lab) (A : Accepted) : Values :=
  { v with saved := fun j hj => if j < 48 then lowNumber A (asNodes u (deepPosition A)) j
    else v.saved j hj }

def fillLow (u : Loc → Lab) (get : Lookup) : Lookup := fun p q =>
  if ok : Uniform2752.Digest.good (BitVec.ofFin q.2) then
    (get p q).map (fun v => v.fillLow u ⟨BitVec.ofFin q.2,ok⟩)
  else none

def LoggedAt (x : Paid) (s : MachineState) : Prop :=
  ∃ d v y u z a b t, Front x d v y u z a b ∧ Launch x d v ∧
    ForwardStored x.h x.p x.entry z a ∧ Held a b s t

variable {x : Paid} {d v z s i : MachineState} {U₀ : Loc → Lab}

theorem fillLow_hit (r : Retained x d v z s i) {get : Lookup} {data : Values}
    (hit : get x.p (ticket x) = some data) :
    fillLow U₀ get x.p (ticket x) = some (data.fillLow U₀ r.a) := by
  have digest : BitVec.ofFin (ticket x).2 = r.a.val := r.digest
  have ok : Uniform2752.Digest.good (BitVec.ofFin (ticket x).2) := by rw [digest]; exact r.a.property
  have same : (⟨BitVec.ofFin (ticket x).2,ok⟩ : Accepted) = r.a := Subtype.ext digest
  rw [fillLow,dif_pos ok,hit,same]
  <;> rfl

theorem Aligned.fillLow {r : Retained x d v z s i} {data : Values}
    (agree : Aligned r data) : Aligned r (data.fillLow U₀ r.a) :=
  ⟨agree.left,agree.right,agree.bank,agree.nonce,agree.ring,agree.leaf,agree.siblings⟩

theorem LoggedAt.link (log : LoggedAt x s) (out : ReturnedOffer x s i)
    (r : Retained x d v z s i) (g : Genuine x.h x.sk U₀) (data : Values)
    (upper : ∀ j hj, 48 ≤ j → data.saved j hj = (triple s.mem j).toNat) :
    SavedLink ((data.fillLow U₀ r.a).row x.roots x.p) x.h s := by
  apply (out.savedIff ((data.fillLow U₀ r.a).row x.roots x.p) rfl).mpr
  intro j hj
  change (if j < 48 then lowNumber r.a (asNodes U₀ (deepPosition r.a)) j
    else data.saved j hj) = _
  split
  · obtain ⟨d',w',y,u,z',a,b,t,f,launch,stored,k⟩ := log
    unfold OwnerFinish.Reads.savedSlot at hj
    have low := stored.low f launch r g j (by omega)
    rw [← low,f.lowSaved k j (by omega) (by omega) (by omega)]
  · exact upper j hj (by omega)

#print axioms fillLow_hit
#print axioms Aligned.fillLow
#print axioms LoggedAt.link
end Routed
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
