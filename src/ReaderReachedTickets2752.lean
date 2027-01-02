import ReaderSeededDeskTests2752
import ReaderInstalledGrant2752

/-! Successful ticket values on common reached annotated histories. -/
namespace Uniform2754.Compiler.Tape.ReaderService

open ShrincsGolf
open _root_.Alias29.U2752
open _root_.Alias29.U2752.Signer.Scan.OwnerFinish (Reads)
open _root_.Alias29.U2752.Signer.Scan.PathWire.Selected (render)
open Channel Channel.Live
open Outer.Joint.ExtMeterB.Seed (Run)
open scoped Classical

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000

namespace TicketRow

theorem pack_salt_eq {r : TicketRow} {q : Key} {z : Signature _root_.Alias29.U2752.SignerLog.sub.sizes}
    (ok : r.pack q = some z) : Signer.IssueWire.wire.salt z = q.1 := by
  unfold pack render at ok
  split at ok
  · rename_i ranges
    rw [← Option.some.inj ok]
    apply ZMod.val_injective
    exact (Wire.pack_salt (ranges.head.attach (r.siblings.fields r.profile))).trans
      (show (r.reads q).array 0 = q.1.val from rfl)
  · contradiction

#print axioms pack_salt_eq
end TicketRow

namespace VisibleDesk.Copy

theorem payload_of_issued_event {sz : Sizes} {B : Type} {n : ℕ}
    (c : Copy sz B n) {m : Message} {z : Signature sz} (j : ℕ)
    (mem : Event.issue m (some z) ∈ (c.path j).1.2) :
    ∃ es, c.payload es m = some z := by
  induction j with
  | zero =>
    change Event.issue m (some z) ∈ ([] : History sz) at mem
    simp at mem
  | succ i ih =>
    obtain ⟨⟨node,es⟩,rel⟩ := path : c.path i
    change Event.issue m (some z) ∈ ((c.source.machine c.tree).step Desk.labels (c.path i)).1.2
      at mem
    rw [path] at mem ih
    cases node with
    | done b => exact ih mem
    | ask q k =>
      obtain ⟨head,headEq⟩ :
          ∃ w, ((c.source.machine c.tree).step Desk.labels ((Raw.ask q k,es),rel)).1.2 =
            Event.read q w :: es := ⟨_,rfl⟩
      rw [headEq] at mem
      rcases List.mem_cons.mp mem with impossible | earlier
      · cases impossible
      · exact ih earlier
    | sign m' k =>
      obtain ⟨view,headEq⟩ :
          ∃ v, ((c.source.machine c.tree).step Desk.labels ((Raw.sign m' k,es),rel)).1.2 =
            Event.issue m' (c.source.sign es m' v) :: es := ⟨_,rfl⟩
      rw [headEq] at mem
      rcases List.mem_cons.mp mem with head | earlier
      · obtain ⟨msgEq,reply⟩ := Event.issue.inj head
        subst m'
        rw [c.view_eq view] at reply
        exact ⟨es,reply.symm⟩
      · exact ih earlier

theorem lookup_of_annotated_issue {sz : Sizes} {B : Type} {n : ℕ}
    (c d : Copy sz B n) {es fs : History sz} (same : c.entries es = d.entries fs)
    {m : Message} {z : Signature sz} (mem : Event.issue m (some z) ∈ es) :
    c.lookup m = d.lookup m := by
  have hit : Entry.issue m (c.lookup m) (some z) ∈ c.entries es :=
    List.mem_map.mpr ⟨Event.issue m (some z),mem,rfl⟩
  rw [same] at hit
  obtain ⟨event,_,eq⟩ := List.mem_map.mp hit
  cases event with
  | read q w => cases eq
  | issue m' payload =>
    change Entry.issue m' (d.lookup m') payload = Entry.issue m (c.lookup m) (some z) at eq
    obtain ⟨msgEq,openingEq,_⟩ := Entry.issue.inj eq
    subst m'
    exact openingEq.symm

#print axioms payload_of_issued_event
#print axioms lookup_of_annotated_issue
end VisibleDesk.Copy

end
end Uniform2754.Compiler.Tape.ReaderService

namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed

open ShrincsGolf
open _root_.Alias29.U2752
open _root_.Alias29.U2752.Signer.IssueWire (wire)
open _root_.Alias29.U2752.Signer.TopTokens (mark)
open _root_.Uniform2752.Digest (pick)
open _root_.Uniform2752.Digest.Payment (held)
open Short2755.Primary.RootGame.Alias29.External (config)
open Short2755.Primary.RootGame.Alias29.External.Projection (chosen msg opening)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open _root_.Uniform2752.Reader.Prep (Tags)
open CappedWriter (size)
open ReaderService ReaderService.VisibleDesk
open Uniform2754.Compiler.Channel Uniform2754.Compiler.Channel.Live
open scoped Classical

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 23000
attribute [local irreducible] _root_.Alias29.U2754.Images.Bank.book

namespace Signing

theorem issue_key_of_some {V : Type} (r : Signing) (d : Menu V) (h : Hash)
    {m : Message} {z : Signature size} (ok : r.issue d h m = some z) :
    ∃ q : TicketRow.Key, opening (config r.game) (starts r.salt) (r.digest d h) m = some q ∧
      wire.salt z = q.1 ∧ (h (msg q.1 m)).toFin = q.2 := by
  change (opening (config r.game) (starts r.salt) (r.digest d h) m).bind
    (fun q => (r.rows q).bind fun row => row.pack q) = some z at ok
  cases lookup : opening (config r.game) (starts r.salt) (r.digest d h) m with
  | none => simp [lookup] at ok
  | some q =>
    have opened := lookup
    unfold opening at opened
    cases salt : chosen (config r.game) (starts r.salt) (r.digest d h) m with
    | none => simp [salt] at opened
    | some u =>
      have found : r.digest d h (q.1,m) = some q.2 := by
        cases dig : r.digest d h (u,m) with
        | none => simp [salt,dig] at opened
        | some y =>
          have eq : (u,y) = q := by simpa [salt,dig] using opened
          subst q
          exact dig
      have word : (h (msg q.1 m)).toFin = q.2 := by
        unfold digest at found
        cases picked : pick (mark r.pair) (h (msg q.1 m)) with
        | none => simp [picked] at found
        | some p =>
          simp only [picked, Option.bind_some] at found
          split at found
          · exact Option.some.inj found
          · contradiction
      cases rowEq : r.rows q with
      | none => simp [lookup,rowEq] at ok
      | some row =>
        have packed : row.pack q = some z := by simpa [lookup,rowEq] using ok
        exact ⟨q,lookup,TicketRow.pack_salt_eq packed,word⟩

#print axioms issue_key_of_some
end Signing

namespace SignedRow

variable {J Z R : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} [Fintype R] {D : Finset Query}
    [MemberTab (Member F T a D R) D] {Q : ℕ} {B : Type}
    (d : DirectData (Member F T a D R)) (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D)

theorem ordinary_issued_key (x : PaidCopy (Member F T a D R) B (Q - 6))
    (same : (paidCopy d hb Q x).lookup =
      let r := compiled (directRows d hb) Q x.member
      opening (config r.signing.game) (starts r.signing.salt) (r.signing.digest r.menu (ordinaryHash x.member)))
    (j : ℕ) {m : Message} {z : Signature size}
    (mem : Event.issue m (some z) ∈ ((paidCopy d hb Q x).path j).1.2) :
    ∃ q : TicketRow.Key, (paidCopy d hb Q x).lookup m = some q ∧ wire.salt z = q.1 ∧
      (ordinaryHash x.member (msg q.1 m)).toFin = q.2 := by
  let r := compiled (directRows d hb) Q x.member
  obtain ⟨es,ok⟩ := (paidCopy d hb Q x).payload_of_issued_event j mem
  have issued : r.signing.issue r.menu (ordinaryHash x.member) m = some z :=
    (ordinaryReply d hb Q x es m).symm.trans ok
  rw [same]
  exact r.signing.issue_key_of_some r.menu (ordinaryHash x.member) issued

theorem reached_tickets_eq
    (x y : PaidCopy (Member F T a D R) B (Q - 6)) (i j : ℕ)
    (left : (paidCopy d hb Q x).lookup =
      let r := compiled (directRows d hb) Q x.member
      opening (config r.signing.game) (starts r.signing.salt) (r.signing.digest r.menu (ordinaryHash x.member)))
    (right : (paidCopy d hb Q y).lookup =
      let r := compiled (directRows d hb) Q y.member
      opening (config r.signing.game) (starts r.signing.salt) (r.signing.digest r.menu (ordinaryHash y.member)))
    (same : (paidCopy d hb Q x).entries ((paidCopy d hb Q x).path i).1.2 =
      (paidCopy d hb Q y).entries ((paidCopy d hb Q y).path j).1.2) :
    tickets point2752 (ordinaryHash x.member) ((paidCopy d hb Q x).path i).1.2 =
      tickets point2752 (ordinaryHash y.member) ((paidCopy d hb Q y).path j).1.2 := by
  let c := paidCopy d hb Q x
  let e := paidCopy d hb Q y
  have history : (c.path i).1.2 = (e.path j).1.2 := ordinary_history_of_same_entries same
  have values (m : Message) (z : Signature size) (hit : Event.issue m (some z) ∈ (c.path i).1.2) :
      ordinaryHash x.member (msg (wire.salt z) m) = ordinaryHash y.member (msg (wire.salt z) m) := by
    have other : Event.issue m (some z) ∈ (e.path j).1.2 := history ▸ hit
    obtain ⟨qx,lx,sx,wx⟩ := ordinary_issued_key d hb x left i hit
    obtain ⟨qy,ly,sy,wy⟩ := ordinary_issued_key d hb y right j other
    have lookup := c.lookup_of_annotated_issue e same hit
    have eq : qx = qy := Option.some.inj (lx.symm.trans (lookup.trans ly))
    subst qy
    rw [sx]
    apply BitVec.eq_of_toNat_eq
    exact congrArg Fin.val (wx.trans wy.symm)
  funext p
  apply Set.ext
  intro ticket
  unfold tickets
  constructor
  · rintro ⟨m,z,hit,cell⟩
    refine ⟨m,z,history ▸ hit,?_⟩
    simpa only [Issued.SplitSalt.ask, values m z hit] using cell
  · rintro ⟨m,z,hit,cell⟩
    have here : Event.issue m (some z) ∈ (c.path i).1.2 := history.symm ▸ hit
    refine ⟨m,z,here,?_⟩
    simpa only [Issued.SplitSalt.ask, ← values m z here] using cell

#print axioms ordinary_issued_key
#print axioms reached_tickets_eq
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed

namespace Uniform2752.Reader.ConcreteKernel.InstalledPosterior

open ShrincsGolf
open _root_.Alias29.U2752 (legacy2752 images2752)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (Tp)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope (bank)
open scoped Classical

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000

theorem seeded_shared_reached_tickets
    (a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes) (Q : ℕ) (input : Input legacy2752.sizes .sign)
    (b₀ : (seededTags a Q input).B)
    (desks : (seededTags a Q input).B → Uniform2754.Compiler.Tape.ReaderService.Desk images2752.sizes)
    (d : DirectData (SeededMember a Q input)) (f : OwnerInputs (SeededMember a Q input))
    (menu : Menu Supplier.Var) (x y : SeededMember a Q input × Tp (Q - 6)) (i j : ℕ) :
    letI := seededMemberTab a Q input
    let W := sharedData input (seededPinnedData a Q input desks b₀ d menu) (pinnedReads f)
      (bank a Q) Q (seededPaidTag a Q input b₀) (seededPaidAccepted a Q input)
    let c := paidCopy W (bank a Q) Q (seededCopies a Q input b₀ desks x)
    let e := paidCopy W (bank a Q) Q (seededCopies a Q input b₀ desks y)
    c.entries (c.path i).1.2 = e.entries (e.path j).1.2 →
      tickets point2752 (ordinaryHash x.1) (c.path i).1.2 =
        tickets point2752 (ordinaryHash y.1) (e.path j).1.2 := by
  intro inst W c e same
  letI := seededMemberTab a Q input
  exact reached_tickets_eq W (bank a Q) (seededCopies a Q input b₀ desks x)
    (seededCopies a Q input b₀ desks y) i j
    (seeded_shared_lookup a Q input b₀ desks d f menu x.1 x.2).symm
    (seeded_shared_lookup a Q input b₀ desks d f menu y.1 y.2).symm same

#print axioms seeded_shared_reached_tickets
end
end Uniform2752.Reader.ConcreteKernel.InstalledPosterior
