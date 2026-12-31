import SignHeadStages
import SignRingSeekFields

/-! Statement and proofs; built by the lead before landing.

The selected handoffs up to the owner's first seek, as in `to_seek_head`, with the state at the end
of the ring copy kept: the same execution gives Search, the input frame and the words the copy
read, so that the guard and sibling bounds can be stated on that state, which the ring run reaches
from the ring entry. -/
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

private theorem prepend' {i c : Nat} (path : Steps image s i c t)
    (run : Piece image q post t rest) : Piece image q post s rest := by
  obtain ⟨_,after⟩ := run
  exact ⟨_,.steps path after⟩

/-- The words of the guard and of the 44 siblings at the seek are the words of `z`, the state at
the end of the ring copy. -/
def CopyFields (t z : MachineState) : Prop :=
  (∀ x, Row2.Lane x → t.getMem (0x70018 + x) = z.getMem (8192 + x)) ∧
  ∀ i, i < 44 → ∀ x, Row2.Lane x →
    t.getMem (Row2.dst .siblings i + x) = z.getMem (Row2.src 8288 i + x)

theorem Ring.seek_fields (r : Ring A old d p n b s) (q : Hash)
    (support : ∀ x, A x → RingRows.Storage x) :
    ∃ t z, RingRows.Run q s t (RingRows.price (height p).value.toNat 44) ∧
      RingRows.Run q s z (RingRows.price (height p).value.toNat 44) ∧
      Search A old d p n b s t ∧ (∀ x, RingRows.InputStorage x → t.getMem x = s.getMem x) ∧
      CopyFields t z := by
  obtain ⟨t,z,run,runz,inst,seek,frame,hg,hs⟩ :=
    Stores.Menu.to_seek_fields q r.parameters r.pc r.base r.height
  have storage : ∀ x, RingRows.Storage x → t.getMem x = s.getMem x :=
    fun x hx => frame x (.inl (.inl hx))
  have next := r.toSaved.move (Frame.seek support seek storage) seek.state
  exact ⟨t,z,run,runz,⟨next,r,inst,seek,
    (seek.saved 0x1908 (by decide) (by decide) (by decide)).trans r.cursor,storage⟩,
    frame,hg,hs⟩

theorem to_seek_head_copy (live : Live entry q mark (withMemory entry q P) (n+1) (b+1) st old)
    (stable : Stable P A) (support : ∀ x, A x → RingRows.Storage x)
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (high : Stores.Menu.High (initialState legacy2752 .sign input) old)
    (select : Digest.select mark st.1 a = some p)
    (pay : Paying old s (2^25 - (n+1)) a p)
    (heap : HT3.Children old)
    (calls : HeadCalls q budget A old p n b) :
    Piece image q (fun t =>
      (∃ d w, AttachedEntry entry q old d n b a p ∧ Search A old d p n b w t ∧
        P (Bitmap.mem t) ∧ (∃ f : SaltRecords p a old d t, HeadTrail f.prior) ∧
        ∃ z, RingRows.Run q w z (RingRows.price (height p).value.toNat 44) ∧ CopyFields t z) ∨
      (∃ l, Retry entry q mark P n b st p l t)) s
      (allowance budget (RingRows.price (height p).value.toNat 44)) := by
  obtain ⟨d,u,_,_,path,_,_,hit,top,decode,table,frame,req⟩ :=
    begin_requests_framed stable.bounds live input high select pay heap
  have base := (pay.keep .x2 (by decide)).trans live.target.state
  have raw : s.getMem 4160 = a.extractLsb' 0 64 :=
    (pay.memory _).trans (live.ready.call.answer a 0 (by decide))
  obtain ⟨ht,idx⟩ := PathWire.owner_words pay.pc base decode pay.args raw
  unfold allowance
  refine prepend' path ?_
  refine calls.follow req live stable (fun t retry => .inr ⟨_,retry⟩) ?_
  intro v two go2 req1
  have one : Request A old d p n b .ht1 v := req1
  refine calls.follow one live stable (fun t retry => .inr ⟨_,retry⟩) ?_
  intro z first go1 req0
  have zero : Request A old d p n b .ht0 z := req0
  refine calls.follow zero live stable (fun t retry => .inr ⟨_,retry⟩) ?_
  intro w last go0 done
  have ring : Ring A old d p n b w := done
  obtain ⟨t,z',run,runz,seek,mem,copy⟩ := ring.seek_fields q support
  have span : Span w t := fun x lo hi => mem x (.inl (.inr ⟨lo,hi⟩))
  let prior : Prior p d t := ⟨u,v,z,w,table,top,frame,two,first,last,span⟩
  have trail : HeadTrail prior := ⟨go2,go1,go0,fun x hx => mem x (.inr hx)⟩
  refine run.piece (.inl ⟨d,w,hit,seek,seek.memory stable live.tables.2,⟨⟨⟨prior,
    (PathWire.attached hit).trans prior.pads,?_,?_,?_,?_⟩,trail.salt⟩,trail⟩,z',runz,copy⟩)
  · exact (seek.fields _ (by unfold Fields; decide)).trans hit.coords.number
  · rw [seek.cursor,owner_cursor]
  · exact (seek.fields _ (by unfold Fields; decide)).trans ht
  · exact (seek.fields _ (by unfold Fields; decide)).trans idx


#print axioms Ring.seek_fields
#print axioms to_seek_head_copy
end Alias29.U2752.Signer.Scan.Attached.Route
