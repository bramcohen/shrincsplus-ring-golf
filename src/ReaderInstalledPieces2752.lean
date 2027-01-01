import ReaderInstalledParts2752

/-! See ReaderInstalledProducer2752 §39. -/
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

open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (UpperMarks AlignedUpper)

open Attached.Route.HeadTrail (nonces labels)
open Uniform2752.CountScreen (newCT)
open Reveal.Opening (Row record half quarter)
open Stores.OwnerOffer.Callback (decoded)

structure Pieces where
  upper : UpperMarks
  half : Reveal.Record
  quarter : Reveal.Record
  answer : BitVec 256
  bank : Fin 21 → ℕ → Reveal.Record
  ring : BitVec 32
  nonce : Fin 4 → BitVec 64
  tip : Fin 4 → BitVec 64 × BitVec 64
  path : Fin 36 → BitVec 64 × BitVec 64

def Pieces.cut (q : Pieces) (j : Fin 21) := 53 - decoded q.answer j

def Pieces.pathValue (q : Pieces) (j : Fin 36) :=
  HT3.value (q.path j).1 (q.path j).2

def Pieces.parts (q : Pieces) : Option Parts :=
  if ok : ∀ j, q.pathValue j < 131 * 2^120 then some {
    upper := q.upper
    left := (OwnerCodec.bytes q.half).toNat
    right := (OwnerCodec.bytes q.quarter).toNat
    bank := fun j => (OwnerCodec.bytes (q.bank j (q.cut j))).toNat
    nonce := fun j => (q.nonce j).toNat
    ring := q.ring.toNat
    leaf := fun j => HT3.value (q.tip j).1 (q.tip j).2 / newCT j.val
    siblings := ⟨q.pathValue,ok⟩ }
  else none

variable {x : Paid} {d w z s i : MachineState}

def tipAt (r : Retained x d w z s i) :=
  OwnerCodec.tip x.rowIndex (observed (profileIndex r.a) x.rowIndex s) s

structure Matches (r : Retained x d w z s i) (q : Pieces) : Prop where
  left : q.half = record (tipAt r) (Row.half.sibling (tipAt r) ((tipAt r).getReg .x17))
  right : q.quarter = record (tipAt r) (Row.quarter.sibling (tipAt r) (half (tipAt r)))
  answer : q.answer = x.h (Stores.OwnerOffer.query s)
  bank : ∀ j, q.bank j (q.cut j) = Reveal.lowerValue (tipAt r)
    (Reveal.atN (0x800000 + 24*(54*j.val + q.cut j)))
  ring : q.ring = (tipAt r).getWord32 (quarter (tipAt r)+48)
  nonce : ∀ j, q.nonce j = nonces r.pr j
  tip : ∀ j, HT3.value (q.tip j).1 (q.tip j).2 = labels r.pr j
  path : ∀ j, q.path j = sibling r j

theorem Matches.project {r : Retained x d w z s i} {q : Pieces} (matchAt : Matches r q) :
    ∃ part, q.parts = some part ∧ part.upper = q.upper ∧ Aligned r part.values := by
  have bounds (j : Fin 36) : q.pathValue j < 131 * 2^120 := by
    rw [Pieces.pathValue,matchAt.path j,
      ← r.source j (sibling r j) (r.pr.earlier.source_at _ _ j)]
    exact r.o.small j
  rw [Pieces.parts,dif_pos bounds]
  refine ⟨_,rfl,rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · exact congrArg (fun v => (OwnerCodec.bytes v).toNat) matchAt.left
  · exact congrArg (fun v => (OwnerCodec.bytes v).toNat) matchAt.right
  · intro j
    change (OwnerCodec.bytes (q.bank j (q.cut j))).toNat =
      (OwnerCodec.bytes (Reveal.lowerValue (tipAt r)
        (OwnerFinish.winningMark (x.h (Stores.OwnerOffer.query s)) j))).toNat
    rw [matchAt.bank j,Pieces.cut,matchAt.answer]
    <;> rfl
  · intro j
    exact congrArg BitVec.toNat (matchAt.nonce j)
  · exact congrArg BitVec.toNat matchAt.ring
  · intro j
    exact congrArg (fun v : ℕ => v / newCT j.val) (matchAt.tip j)
  · intro j
    exact congrArg (fun v : BitVec 64 × BitVec 64 => HT3.value v.1 v.2) (matchAt.path j)

#print axioms Matches.project
end Routed
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
