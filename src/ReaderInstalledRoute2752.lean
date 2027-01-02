import ReaderInstalledHit2752

/-! Route all tickets, independently of which signs occur.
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

structure Values where
  saved : ∀ i, OwnerFinish.Reads.savedSlot i → ℕ
  left : ℕ
  right : ℕ
  bank : Fin 21 → ℕ
  nonce : Fin 4 → ℕ
  ring : ℕ
  leaf : Fin 4 → ℕ
  siblings : Opp

def Values.row (v : Values) (pair : Node × Node) (p : Uniform2752.Digest.Place) : TicketRow where
  profile := profile p
  saved := v.saved
  left := v.left
  right := v.right
  bank := v.bank
  nonce := v.nonce
  ring := v.ring
  root := Top.quotient (if p.2.2.2.val < 256 then pair.2 else pair.1)
  leaf := v.leaf
  siblings := v.siblings

abbrev Lookup := Uniform2752.Digest.Place → TicketRow.Key → Option Values

def table (pair : Node × Node) (active : Uniform2752.Digest.Place → Prop)
    (get : Lookup) (q : TicketRow.Key) : Option TicketRow :=
  (pick (mark pair) (BitVec.ofFin q.2)).bind fun p =>
    if active p then (get p q).map (fun v => v.row pair p) else none

def ticket (x : Paid) : TicketRow.Key := (x.r,x.a.toFin)

theorem routed {active : Uniform2752.Digest.Place → Prop} {get : Lookup}
    {x : Paid} {v : Values} (live : active x.p) (hit : get x.p (ticket x) = some v) :
    table x.roots active get (ticket x) = some (v.row x.roots x.p) := by
  have sel : pick (mark x.roots) (BitVec.ofFin (ticket x).2) = some x.p :=
    (selectPhys_some x.selected).1
  unfold table
  rw [sel]
  change (if active x.p then (get x.p (ticket x)).map (fun u => u.row x.roots x.p) else none) = _
  rw [if_pos live,hit]
  rfl

variable {x : Paid} {d w z s i : MachineState} (r : Retained x d w z s i)

def sibling (j : Fin 36) :=
  r.pr.earlier.siblingAt x.rowIndex (observed (profile x.p) x.rowIndex s) j

structure Aligned (v : Values) : Prop where
  left : v.left = r.reads.left
  right : v.right = r.reads.right
  bank : ∀ j, v.bank j = r.reads.bank j
  nonce : ∀ j, v.nonce j = r.reads.nonce j
  ring : v.ring = r.reads.ring
  leaf : ∀ j, v.leaf j = r.reads.leaf j
  siblings : ∀ j, v.siblings.val j = HT3.value (sibling r j).1 (sibling r j).2

theorem sources {v : Values} (a : Aligned r v) :
    (v.row x.roots x.p).Sources (ticket x) (profileIndex r.a) r.reads r.o := by
  refine ⟨r.idx.symm,?_,a.left,a.right,a.bank,a.nonce,a.ring,rfl,a.leaf,?_⟩
  · change x.r.val = (SignerLog.CapIssue.salt x.entry x.h x.n).val
    rw [x.salt_eq]
  · intro j
    exact (a.siblings j).trans (r.source j (sibling r j) (r.pr.earlier.source_at _ _ j)).symm

#print axioms routed
#print axioms sources
end Routed
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
