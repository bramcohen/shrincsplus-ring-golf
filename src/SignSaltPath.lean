import SignPathRoute

/-! Keep both salt limbs from the paid decoder while collecting the
four earlier path walks. In the tree bodies the extra frame is needed
only on selection. -/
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

def SameSalt (s t : MachineState) : Prop :=
  t.getMem 0x70000 = s.getMem 0x70000 ∧ t.getMem 0x70008 = s.getMem 0x70008

theorem SameSalt.trans (x : SameSalt s t) (y : SameSalt t u) : SameSalt s u :=
  ⟨y.1.trans x.1, y.2.trans x.2⟩

theorem SameSalt.read (salt : SameSalt d s) (hit : AttachedEntry entry q old d n b a p) :
    let x := Loop.nonce (Loop.baseOf entry q) (2^25) n
    s.getMem 0x70000 = BitVec.ofNat 64 x.val ∧
      s.getMem 0x70008 = BitVec.ofNat 64 (x.val / 2^64) :=
  ⟨salt.1.trans hit.salt.1, salt.2.trans hit.salt.2⟩

theorem SameSalt.top {r : Nat} (out : HT3.Output r s t) : SameSalt s t :=
  ⟨out.frame _ (by unfold HT3.Protected; decide), out.frame _ (by unfold HT3.Protected; decide)⟩

theorem SameSalt.lower {r k : Nat} {ps : Lower.Pairs}
    (out : Handoff l r k ps s t) : SameSalt s t := by
  constructor <;> apply out.frame <;> cases l <;>
    exact ⟨⟨.inl (by decide), by decide⟩, by decide, .inl (by decide)⟩

/-- The packer input frame includes all three salt words outside the row-2
outputs, as well as the entire path buffer. -/
theorem Ring.seek_inputs (r : Ring A old d p n b s) (q : Hash)
    (support : ∀ x, A x → RingRows.Storage x) :
    ∃ t, RingRows.Run q s t (RingRows.price (height p).value.toNat 44) ∧
      Search A old d p n b s t ∧ (∀ x, RingRows.InputStorage x → t.getMem x = s.getMem x) := by
  obtain ⟨t,run,inst,seek,frame⟩ := Stores.Menu.to_seek_inputs q r.parameters r.pc r.base r.height
  have storage : ∀ x, RingRows.Storage x → t.getMem x = s.getMem x :=
    fun x hx => frame x (.inl (.inl hx))
  have next := r.toSaved.move (Frame.seek support seek storage) seek.state
  exact ⟨t,run,⟨next,r,inst,seek,
    (seek.saved 0x1908 (by decide) (by decide) (by decide)).trans r.cursor,storage⟩,
    frame⟩

theorem Ring.seek_salt (r : Ring A old d p n b s) (q : Hash)
    (support : ∀ x, A x → RingRows.Storage x) :
    ∃ t, RingRows.Run q s t (RingRows.price (height p).value.toNat 44) ∧
      Search A old d p n b s t ∧ Span s t ∧ SameSalt s t := by
  obtain ⟨t,run,search,frame⟩ := r.seek_inputs q support
  exact ⟨t,run,search,fun x lo hi => frame x (.inl (.inr ⟨lo,hi⟩)),
    frame _ (by right; decide), frame _ (by right; decide)⟩

def SaltCalls (h : Hash) (fee : Layer → Nat) (support : Word → Prop)
    (scan : MachineState) (place : Place) (left paid : Nat) :=
  ∀ {d l v}, Request support scan d place left paid l v →
    Piece image h (fun w => Report support place l v w ∧
      (w.getReg .x10 = 1 → Span v w ∧ SameSalt v w)) v (fee l)

theorem SaltCalls.of_run (bodies : ∀ {d l v}, Request A old d p n b l v →
    ∃ w k, RingRows.Run q v w k ∧ k ≤ budget l ∧ Report A p l v w ∧
      (w.getReg .x10 = 1 → Span v w ∧ SameSalt v w)) : SaltCalls q budget A old p n b := by
  intro d l v req
  obtain ⟨w,k,run,lim,out⟩ := bodies req
  obtain ⟨o,r⟩ := run.piece (post := fun w =>
    Report A p l v w ∧ (w.getReg .x10 = 1 → Span v w ∧ SameSalt v w)) out
  exact ⟨o,r.weaken lim le_rfl⟩

private theorem end_call {test : MachineState → Prop} (run : Piece image q test s 0)
    (done : ∀ t, test t → post t) : Piece image q post s rest := by
  obtain ⟨o,r⟩ := PaidSign.Piece.bind (c := 0) (final := post) run (fun t ht => ⟨0,.next (done t ht)⟩)
  exact ⟨o,r.weaken (Nat.zero_le rest) le_rfl⟩

/-- Keep the actual selected handoff and any additional frame supplied by
the tree body. Retry and terminal paths need only the original report. -/
theorem Request.follow_selected {R : MachineState → Prop} {fee : Nat}
    (req : Request A old d p n b l s)
    (call : Piece image q (fun w => Report A p l s w ∧
      (w.getReg .x10 = 1 → Span s w ∧ R w)) s fee)
    (live : Live entry q mark (withMemory entry q P) (n+1) (b+1) st old)
    (stable : Stable P A)
    (retry : ∀ t, Retry entry q mark P n b st p l t → post t)
    (hit : ∀ t, ∀ stage : PathWire.Stage p (lower l) s t, R stage.first →
      Handoff l (row p l) (Route.cursor p l) stage.pairs stage.first t →
      Following A old d p n b l t → Piece image q post t rest) :
    Piece image q post s (fee + rest) := by
  refine call.bind ?_
  rintro t ⟨back,frame⟩
  rcases back.tag with selected | miss | stop
  · obtain ⟨span,same⟩ := frame selected
    have prev := req.toSaved.move back.frame back.base
    obtain ⟨cur,pairs,pick⟩ := back.selected selected
    obtain ⟨v,u,j,c,go,_,_,path,keep,after,out⟩ :=
      (pick.inputs prev (cur.trans req.cursor)).handoff_framed back.back selected
    rw [row_eq,cursor_eq] at path
    obtain ⟨_,tail⟩ := hit u ⟨t,v,pairs,prev.table,span,path,keep,after⟩
      same out (advance stable.bounds prev out)
    exact ⟨_,.steps go tail⟩
  · exact end_call (back.failed req live stable miss) retry
  · exact end_call (stopped_piece back.back stop q) (fun _ h => h.elim)

theorem SaltCalls.follow (calls : SaltCalls q budget A old p n b)
    (req : Request A old d p n b l s) (salt : SameSalt d s)
    (live : Live entry q mark (withMemory entry q P) (n+1) (b+1) st old)
    (stable : Stable P A)
    (retry : ∀ t, Retry entry q mark P n b st p l t → post t)
    (hit : ∀ t, PathWire.Stage p (lower l) s t → SameSalt d t →
      Following A old d p n b l t → Piece image q post t rest) :
    Piece image q post s (budget l + rest) := by
  refine req.follow_selected (R := SameSalt s) (calls req) live stable retry ?_
  intro t stage same out next
  exact hit t stage ((salt.trans same).trans (.lower out)) next

structure SaltRecords (p : Place) (a : BitVec 256) (old d s : MachineState)
    extends Records p a old d s where
  salt : SameSalt d s

private theorem before_decode {j c : Nat} (run : Steps image s j c t)
    (tail : Piece image q post t rest) : Piece image q post s rest := by
  obtain ⟨_,after⟩ := tail
  exact ⟨_,.steps run after⟩

/-- Start at the actual paid PC. On reaching owner seek the salt refers
to the same decoded state as the earlier paths and the copied coordinates. -/
theorem to_seek_salt (live : Live entry q mark (withMemory entry q P) (n+1) (b+1) st old)
    (stable : Stable P A) (support : ∀ x, A x → RingRows.Storage x)
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (high : Stores.Menu.High (initialState legacy2752 .sign input) old)
    (select : Digest.select mark st.1 a = some p)
    (pay : Paying old s (2^25 - (n+1)) a p)
    (heap : HT3.Children old)
    (calls : SaltCalls q budget A old p n b) :
    Piece image q (fun t =>
      (∃ d w, AttachedEntry entry q old d n b a p ∧ Search A old d p n b w t ∧
        P (Bitmap.mem t) ∧ Nonempty (SaltRecords p a old d t)) ∨
      (∃ l, Retry entry q mark P n b st p l t)) s
      (allowance budget (RingRows.price (height p).value.toNat 44)) := by
  obtain ⟨d,u,_,_,path,_,_,hit,top,decode,table,frame,req⟩ :=
    begin_requests_framed stable.bounds live input high select pay heap
  have base := (pay.keep .x2 (by decide)).trans live.target.state
  have raw : s.getMem 4160 = a.extractLsb' 0 64 :=
    (pay.memory _).trans (live.ready.call.answer a 0 (by decide))
  obtain ⟨ht,idx⟩ := PathWire.owner_words pay.pc base decode pay.args raw
  unfold allowance
  refine before_decode path ?_
  refine calls.follow req (.top top) live stable (fun t retry => .inr ⟨_,retry⟩) ?_
  intro v two salt1 req1
  have one : Request A old d p n b .ht1 v := req1
  refine calls.follow one salt1 live stable (fun t retry => .inr ⟨_,retry⟩) ?_
  intro z first salt0 req0
  have zero : Request A old d p n b .ht0 z := req0
  refine calls.follow zero salt0 live stable (fun t retry => .inr ⟨_,retry⟩) ?_
  intro w last salt done
  have ring : Ring A old d p n b w := done
  obtain ⟨t,run,seek,span,kept⟩ := ring.seek_salt q support
  let prior : Prior p d t := ⟨u,v,z,w,table,top,frame,two,first,last,span⟩
  refine run.piece (.inl ⟨d,w,hit,seek,seek.memory stable live.tables.2,⟨⟨⟨prior,
    (PathWire.attached hit).trans prior.pads,?_,?_,?_,?_⟩,salt.trans kept⟩⟩⟩)
  · exact (seek.fields _ (by unfold Fields; decide)).trans hit.coords.number
  · rw [seek.cursor,owner_cursor]
  · exact (seek.fields _ (by unfold Fields; decide)).trans ht
  · exact (seek.fields _ (by unfold Fields; decide)).trans idx

#print axioms SameSalt.read
#print axioms Ring.seek_salt
#print axioms SaltCalls.follow
#print axioms to_seek_salt
end Alias29.U2752.Signer.Scan.Attached.Route
