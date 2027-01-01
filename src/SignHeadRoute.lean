import SignHeadStages

/-! The paid entry and selected handoffs up to the owner's first seek.
Keep the intermediate pairs and all writes to the fixed head slots. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Place Mark)
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open PathWire (Span Prior SamePads profile owner ownerStart ownerRow)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
attribute [local irreducible] SaltWire.index SaltWire.hide RingRows.price

variable {A : Word → Prop} {old d s t u entry : MachineState} {p : Place}
  {n b rest : Nat} {q : Hash} {a : BitVec 256} {mark : Mark} {l : Layer}
  {P : Projection} {st : St} {budget : Layer → Nat} {post : MachineState → Prop}

private theorem prepend {i c : Nat} (path : Steps image s i c t)
    (run : Piece image q post t rest) : Piece image q post s rest := by
  obtain ⟨_,after⟩ := run
  exact ⟨_,.steps path after⟩

/-- The ring execution may establish extra facts at the owner seek.
They belong to the same state as the search and the preserved input words. -/
def HeadSeek (q : Hash) (A : Word → Prop) (old : MachineState) (p : Place)
    (n b : Nat) (Q : MachineState → Prop) :=
  ∀ {d w}, Ring A old d p n b w →
    ∃ t, RingRows.Run q w t (RingRows.price (height p).value.toNat 44) ∧
      Search A old d p n b w t ∧ Q t ∧
      (∀ x, RingRows.InputStorage x → t.getMem x = w.getMem x)

theorem HeadSeek.plain (q : Hash) (support : ∀ x, A x → RingRows.Storage x) :
    HeadSeek q A old p n b (fun _ => True) := by
  intro d w ring
  obtain ⟨t,run,seek,frame⟩ := ring.seek_inputs q support
  exact ⟨t,run,seek,trivial,frame⟩

theorem to_seek_head_with {Q : MachineState → Prop}
    (live : Live entry q mark (withMemory entry q P) (n+1) (b+1) st old)
    (stable : Stable P A) (setup : HeadSeek q A old p n b Q)
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (high : Stores.Menu.High (initialState legacy2752 .sign input) old)
    (select : Digest.select mark st.1 a = some p)
    (pay : Paying old s (2^25 - (n+1)) a p)
    (heap : HT3.Children old)
    (calls : HeadCalls q budget A old p n b) :
    Piece image q (fun t =>
      (∃ d w, AttachedEntry entry q old d n b a p ∧ Search A old d p n b w t ∧
        P (Bitmap.mem t) ∧ Q t ∧ ∃ f : SaltRecords p a old d t, HeadTrail f.prior) ∨
      (∃ l, Retry entry q mark P n b st p l t)) s
      (allowance budget (RingRows.price (height p).value.toNat 44)) := by
  obtain ⟨d,u,_,_,path,_,_,hit,top,decode,table,frame,req⟩ :=
    begin_requests_framed stable.bounds live input high select pay heap
  have base := (pay.keep .x2 (by decide)).trans live.target.state
  have raw : s.getMem 4160 = a.extractLsb' 0 64 :=
    (pay.memory _).trans (live.ready.call.answer a 0 (by decide))
  obtain ⟨ht,idx⟩ := PathWire.owner_words pay.pc base decode pay.args raw
  unfold allowance
  refine prepend path ?_
  refine calls.follow req live stable (fun t retry => .inr ⟨_,retry⟩) ?_
  intro v two go2 req1
  have one : Request A old d p n b .ht1 v := req1
  refine calls.follow one live stable (fun t retry => .inr ⟨_,retry⟩) ?_
  intro z first go1 req0
  have zero : Request A old d p n b .ht0 z := req0
  refine calls.follow zero live stable (fun t retry => .inr ⟨_,retry⟩) ?_
  intro w last go0 done
  have ring : Ring A old d p n b w := done
  obtain ⟨t,run,seek,extra,mem⟩ := setup ring
  have span : Span w t := fun x lo hi => mem x (.inl (.inr ⟨lo,hi⟩))
  let prior : Prior p d t := ⟨u,v,z,w,table,top,frame,two,first,last,span⟩
  have trail : HeadTrail prior := ⟨go2,go1,go0,fun x hx => mem x (.inr hx)⟩
  refine run.piece (.inl ⟨d,w,hit,seek,seek.memory stable live.tables.2,extra,⟨⟨prior,
    (PathWire.attached hit).trans prior.pads,?_,?_,?_,?_⟩,trail.salt⟩,trail⟩)
  · exact (seek.fields _ (by unfold Fields; decide)).trans hit.coords.number
  · rw [seek.cursor,owner_cursor]
  · exact (seek.fields _ (by unfold Fields; decide)).trans ht
  · exact (seek.fields _ (by unfold Fields; decide)).trans idx

theorem to_seek_head (live : Live entry q mark (withMemory entry q P) (n+1) (b+1) st old)
    (stable : Stable P A) (support : ∀ x, A x → RingRows.Storage x)
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (high : Stores.Menu.High (initialState legacy2752 .sign input) old)
    (select : Digest.select mark st.1 a = some p)
    (pay : Paying old s (2^25 - (n+1)) a p)
    (heap : HT3.Children old)
    (calls : HeadCalls q budget A old p n b) :
    Piece image q (fun t =>
      (∃ d w, AttachedEntry entry q old d n b a p ∧ Search A old d p n b w t ∧
        P (Bitmap.mem t) ∧ ∃ f : SaltRecords p a old d t, HeadTrail f.prior) ∨
      (∃ l, Retry entry q mark P n b st p l t)) s
      (allowance budget (RingRows.price (height p).value.toNat 44)) := by
  simpa only [true_and] using
    to_seek_head_with live stable (HeadSeek.plain q support) input high select pay heap calls

#print axioms to_seek_head_with
#print axioms to_seek_head
end Alias29.U2752.Signer.Scan.Attached.Route
