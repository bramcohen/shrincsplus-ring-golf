import ReaderSharedCatalog2752
import Uniform2752NonceOwnerFocused

/-! The equal-tag receipt comparisons of ReaderReceiptBytesAssembly2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Calls.Wire (widen)
open Physical (packed)
open CappedWriter (Trial size)
open Channel Channel.Live Uniform2752.Reader.PM
open Short2755.Primary.RootGame.FitsCert (P)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open _root_.Uniform2752.Reader.Prep (Tags)
open _root_.Uniform2752.Reader.PlaceLayers (cls)
open _root_.Alias29.U2754.Images
open _root_.Alias29.U2752 (legacy2752)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (PaidKept)
open ReaderService (TicketRow)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
attribute [local irreducible] Bank.book

namespace SignedRow
open ReturnChoice.Source (Receipt)
variable {J Z R : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} [Fintype R] {D : Finset Query}
    [MemberTab (Member F T a D R) D]
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (d : DirectData (Member F T a D R)) (f : OwnerInputs (Member F T a D R))
    (hb : Bank.book ⊆ D) (Q : ℕ)

local notation "offer" => offerInputs input f
local notation "data" => orderedData d offer
local notation "source" => issuedSource data hb Q

structure ReceiptSupport (t u : Member F T a D R) : Prop where
  pair : (source t).pair = (source u).pair
  raw : (source t).raw = (source u).raw
  direct : ∀ q, DirectGate.Direct q → (source u).hash q = (source t).hash q
  classified : ∀ q i, cls q = some i → (source u).hash q = (source t).hash q
  table : orderedTable d offer t = orderedTable d offer u
  vector : ordinaryVector d.row t = ordinaryVector d.row u

structure ReceiptAgreement (t u : Member F T a D R) : Prop where
  pair : (source t).pair = (source u).pair
  raw : (source t).raw = (source u).raw
  labels : U (source t).seed (source t).hash = U (source u).seed (source u).hash
  direct : ∀ q, DirectGate.Direct q → (source u).hash q = (source t).hash q
  classified : ∀ q i, cls q = some i → (source u).hash q = (source t).hash q
  table : orderedTable d offer t = orderedTable d offer u
  vector : ordinaryVector d.row t = ordinaryVector d.row u

/-- An observed issue names the decoder ticket read from its accepted receipt. -/
theorem issued_ticket_of_receipt {V : Type} {s : ReturnChoice.Source V}
    {w : Trial Empty} {m : Message} {z : Signature size} {l : Receipt}
    (al : l.At s w m (issuedKey w m z) z) (H : Hash) (es : History size)
    (point : w.P = point2752) (seen : Event.issue m (some z) ∈ es)
    (agree : H (_root_.Alias29.U2752.Issued.SplitSalt.ask m
      (_root_.Alias29.U2752.Signer.IssueWire.wire.salt z)) =
      w.h (_root_.Alias29.U2752.Issued.SplitSalt.ask m
        (_root_.Alias29.U2752.Signer.IssueWire.wire.salt z))) :
    (Short2755.Primary.RootGame.Alias29.Draw2754P.read point2752 l.r.a.val.toFin).2 ∈
      tickets point2752 H es l.x.p := by
  let q := _root_.Alias29.U2752.Issued.SplitSalt.ask m
    (_root_.Alias29.U2752.Signer.IssueWire.wire.salt z)
  have word : l.r.a.val.toFin = (H q).toFin := by
    calc
      l.r.a.val.toFin = l.x.a.toFin := congrArg BitVec.toFin l.r.digest.symm
      _ = (w.h q).toFin := al.word
      _ = (H q).toFin := congrArg BitVec.toFin agree.symm
  refine ⟨m, z, seen, ?_⟩
  apply Prod.ext
  · change (Short2755.Primary.RootGame.Alias29.Draw2754P.read point2752 (H q).toFin).1 = l.x.p
    rw [← word, ← point]
    change w.place m z = l.x.p
    exact al.place.symm
  · rw [word]

private theorem receiptOwnerCells {t u : Member F T a D R}
    (agreement : ReceiptSupport input d f hb Q t u)
    {w v : Trial Empty} {m n : Message} {z y : Signature size} {q : TicketRow.Key}
    (left : (source t).Reached D w m z) (right : (source u).Reached D v n y)
    (keyL : q = issuedKey w m z) (keyR : q = issuedKey v n y)
    {l r : Receipt} (al : l.At (source t) w m q z) (ar : r.At (source u) v n q y)
    (tl : l.Calls) (tr : r.Calls) (pl : PaidKept l.x) (pr : PaidKept r.x)
    (same : l.Shared r) : l.PaidCells r := by
  have startL : ReachedStart d offer hb Q t := reachedStart_offer input d f hb Q t
  have startR : ReachedStart d offer hb Q u := reachedStart_offer input d f hb Q u
  have activeL : (orderedCache d offer t).active l.x.p := al.active left
  have activeR : (orderedCache d offer u).active r.x.p := ar.active right
  obtain ⟨seekL, inputL, highL⟩ := startL w m z left q keyL l al tl pl activeL
  obtain ⟨seekR, inputR, highR⟩ := startR v n y right q keyR r ar tr pr activeR
  obtain ⟨e, yesL⟩ := activeL.1
  have yesR : orderedTable d offer u l.x.p = some e := by
    rw [← agreement.table]
    exact yesL
  rw [← same.place] at seekR highR activeR
  have fixedL := directFixed data hb Q t
  have fixedR := directFixed data hb Q u
  have alignedL : Count.AlignedOffer e (ordinaryVector d.row t l.x.p) l.x l.i :=
    al.focused left.fit hb fixedL rfl seekL highL yesL
      (orderedExamined d offer hb Q t l.x.p activeL yesL)
  have alignedR : Count.AlignedOffer e (ordinaryVector d.row u l.x.p) r.x r.i :=
    ar.focused right.fit hb fixedR same.place.symm seekR highR yesR
      (orderedExamined d offer hb Q u l.x.p activeR yesR)
  rw [← agreement.vector] at alignedR
  exact same.alignedCells rfl alignedL alignedR

theorem reached_bytes_eq_of_lowSlots {t u : Member F T a D R}
    (agreement : ReceiptSupport input d f hb Q t u)
    {w v : Trial Empty} {m n : Message} {z y : Signature size}
    (left : (source t).Reached D w m z) (right : (source u).Reached D v n y)
    (keyEq : issuedKey w m z = issuedKey v n y)
    (slots : ∀ l r : Receipt, l.At (source t) w m (issuedKey w m z) z →
      r.At (source u) v n (issuedKey w m z) y → l.Shared r →
      ∀ i, i = 1 ∨ 4 ≤ i ∧ i < 48 →
      Count.lowSlot r.r.a (widen (packed r.x.p)) (U (source t).seed (source t).hash) i =
        Count.lowSlot r.r.a (widen (packed r.x.p)) (U (source u).seed (source u).hash) i) : z = y := by
  obtain ⟨l,al,tl,pl,rl⟩ := left.producePaid
  obtain ⟨r,ar,tr,pr,rr⟩ := right.producePaid
  rw [← keyEq] at ar
  have callsL := Receipt.callsOf tl
  have callsR := Receipt.callsOf tr
  have same := al.sharedAcross ar agreement.pair
  have cells := receiptOwnerCells input d f hb Q agreement left right rfl keyEq
    al ar callsL callsR pl pr same
  have fixedL := directFixed data hb Q t
  have fixedR := directFixed data hb Q u
  have packL : (source t).menu.chainPacket =
      (UpperWalk.undo (source t).raw (source t).hash D).packet hb := rfl
  have packR : (source u).menu.chainPacket =
      (UpperWalk.undo (source u).raw (source u).hash D).packet hb := rfl
  have mix : TopReplay.mixed (source t).raw (source t).hash =
      TopReplay.mixed (source u).raw (source u).hash := by
    unfold TopReplay.mixed UpperWalk.mix
    funext query
    cases h : cls query with
    | none => simp [h, agreement.raw]
    | some i => simpa only [h, Option.isSome_some, if_true] using
        (agreement.classified query i h).symm
  have topLeaves := al.commonTopAcross ar left right hb packL packR mix
  obtain ⟨top, topPath, _, upperHits⟩ := al.upperAndCarryAcross ar left right hb
    fixedL fixedR packL packR agreement.raw mix agreement.direct agreement.classified callsL callsR same
  have marks := al.selectedMarksAcross ar left right hb packL packR mix same
  have selected := marks.upper (same.topMarks topLeaves pl pr)
  have dl := al.directReads left.fit hb fixedL
  have dr : r.DirectReads (source t).hash := fun q h =>
    (ar.directReads right.fit hb fixedR q h).trans (agreement.direct q h)
  have matched : l.MatchedChoices r := ⟨cells.owner,upperHits⟩
  have remaining : l.RemainingCells r :=
    ⟨fun i range => al.lowWordsAcross_of_slots ar left.fit right.fit hb rl rr same i range
        (slots l r al ar same i range),
      cells.left,cells.right,marks.bank,cells.ring,top,topPath,cells.ownerPath,matched,selected⟩
  obtain ⟨answer,upper⟩ := same.callbacks dl dr matched.pairs selected
  exact same.sameBytes (same.compareRemaining remaining answer upper).fields al.bytes ar.bytes

theorem reached_bytes_eq {t u : Member F T a D R}
    (agreement : ReceiptAgreement input d f hb Q t u)
    {w v : Trial Empty} {m n : Message} {z y : Signature size}
    (left : (source t).Reached D w m z) (right : (source u).Reached D v n y)
    (keyEq : issuedKey w m z = issuedKey v n y) : z = y := by
  have support : ReceiptSupport input d f hb Q t u :=
    ⟨agreement.pair, agreement.raw, agreement.direct, agreement.classified, agreement.table, agreement.vector⟩
  apply reached_bytes_eq_of_lowSlots input d f hb Q support left right keyEq
  intro l r _ _ _ i _
  rw [agreement.labels]

theorem sharedKeyBytes_of_receiptAgreement {B : Type} (tag : Member F T a D R → B)
    (agreement : ∀ t u, tag t = tag u → ReceiptAgreement input d f hb Q t u) :
    SharedKeyBytes input d f hb Q tag := by
  intro t u tags w v m n z y left right keyEq
  exact reached_bytes_eq input d f hb Q (agreement t u tags) left right keyEq

#print axioms reached_bytes_eq
#print axioms reached_bytes_eq_of_lowSlots
#print axioms sharedKeyBytes_of_receiptAgreement
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
