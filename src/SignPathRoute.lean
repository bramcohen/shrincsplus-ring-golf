import SignPathGaps

/-! From a paid candidate through all four earlier walks to owner
seek. On selection the three tree bodies must retain the path area.
The caller supplies the corresponding proof for every other step. -/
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
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000
attribute [local irreducible] SaltWire.index SaltWire.hide RingRows.price

variable {A : Word → Prop} {old decoded s t u entry : MachineState} {p : Place}
  {n b rest : Nat} {q : Hash} {a : BitVec 256} {mark : Mark} {l : Layer}
  {P : Projection} {st : St} {budget : Layer → Nat} {post : MachineState → Prop}

/-- The ordinary caller contract with a memory frame only on
selected tree returns, before the first dispatch instruction. -/
def PathCalls (h : Hash) (fee : Layer → Nat) (support : Word → Prop)
    (scan : MachineState) (place : Place) (left paid : Nat) :=
  ∀ {d l v}, Request support scan d place left paid l v →
    Piece image h (fun w => Report support place l v w ∧
      (w.getReg .x10 = 1 → Span v w)) v (fee l)

theorem PathCalls.of_run (bodies : ∀ {d l v}, Request A old d p n b l v →
    ∃ w k, RingRows.Run q v w k ∧ k ≤ budget l ∧ Report A p l v w ∧
      (w.getReg .x10 = 1 → Span v w)) : PathCalls q budget A old p n b := by
  intro d l v req
  obtain ⟨w,k,run,lim,out⟩ := bodies req
  obtain ⟨o,r⟩ := run.piece (post := fun w =>
    Report A p l v w ∧ (w.getReg .x10 = 1 → Span v w)) out
  exact ⟨o,r.weaken lim le_rfl⟩

private theorem continue_or_close {test : MachineState → Prop} (run : Piece image q test s 0)
    (done : ∀ t, test t → post t) : Piece image q post s rest := by
  have finish : Piece image q post s (0+0) :=
    run.bind (fun t ht => ⟨0,.next (done t ht)⟩)
  obtain ⟨o,r⟩ := finish
  exact ⟨o,r.weaken (Nat.zero_le rest) le_rfl⟩

theorem PathCalls.follow (calls : PathCalls q budget A old p n b)
    (req : Request A old decoded p n b l s)
    (live : Live entry q mark (withMemory entry q P) (n+1) (b+1) st old)
    (stable : Stable P A)
    (retry : ∀ t, Retry entry q mark P n b st p l t → post t)
    (hit : ∀ t, PathWire.Stage p (lower l) s t →
      Following A old decoded p n b l t → Piece image q post t rest) :
    Piece image q post s (budget l + rest) := by
  refine (calls req).bind ?_
  rintro t ⟨back,frame⟩
  rcases back.tag with selected | miss | stop
  · obtain ⟨u,_,_,run,_,_,⟨stage⟩,next⟩ := back.stage stable.bounds req selected (frame selected)
    obtain ⟨_,tail⟩ := hit u stage next
    exact ⟨_,.steps run tail⟩
  · exact continue_or_close (back.failed req live stable miss) retry
  · exact continue_or_close (stopped_piece back.back stop q) (fun _ h => h.elim)

/-- The memory needed to complete a walk when an owner is selected.
The owner index and height are reads of the original decoder output. -/
structure Records (p : Place) (a : BitVec 256) (old decoded s : MachineState) where
  prior : Prior p decoded s
  pads : SamePads old s
  number : s.getMem 0x1900 = HT3.word (profile p).val
  path : s.getMem 0x1908 = HT3.dst (ownerStart (profile p))
  height : s.getMem 4376 = HT3.word (OwnerPath.height (owner (profile p)))
  index : s.getMem 4368 = HT3.word (ownerRow a (profile p))

def Records.move (f : Records p a old decoded s) (span : Span s t)
    (header : ∀ x : Word, x ∈ [0x1900,0x1908,4376,4368] → t.getMem x = s.getMem x) :
    Records p a old decoded t :=
  ⟨f.prior.move span,f.pads.trans span.pads,
    (header 0x1900 (by decide)).trans f.number,(header 0x1908 (by decide)).trans f.path,
    (header 4376 (by decide)).trans f.height,(header 4368 (by decide)).trans f.index⟩

/-- The interval frame supplied by an owner menu result transports
the same records through another tip. -/
def Records.move_fixed (f : Records p a old decoded s) (fixed : ∀ x : Word,
    x.toNat < 0x1928 ∨ (0x1980 ≤ x.toNat ∧ x.toNat < 0x2000) ∨
    (0x2060 ≤ x.toNat ∧ x.toNat < 0x80000) ∨ 0x800000 ≤ x.toNat →
    t.getMem x = s.getMem x) : Records p a old decoded t := by
  refine f.move (fun x lo hi => fixed x (.inr (.inr (.inl (by omega))))) ?_
  intro x hx
  apply fixed x
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl <;> decide

/-- The first owner return gives its own cursor equation, saved
decoder fields and a frame covering the path buffer. -/
def Records.move_saved (f : Records p a old decoded s) (fromState : Saved A old decoded p n b s)
    (toState : Saved A old decoded p n b t)
    (path : t.getMem 0x1908 = HT3.dst (cursor p .ht0 + depth p .ht0))
    (below : ∀ x : Word, 0x2060 ≤ x.toNat → x.toNat < 0x80000 → t.getMem x = s.getMem x) :
    Records p a old decoded t := by
  refine f.move (fun x lo hi => below x (by omega) (by omega)) ?_
  intro x hx
  by_cases same : x = 0x1908
  · rw [same,path,owner_cursor,f.path]
  have inside : Fields x := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> unfold Fields <;> first | decide | contradiction
  exact (toState.fields _ inside).trans (fromState.fields _ inside).symm

private theorem before_steps {i c : Nat} (run : Steps image s i c t)
    (next : Piece image q post t rest) : Piece image q post s rest := by
  obtain ⟨_,tail⟩ := next
  exact ⟨_,.steps run tail⟩

/-- The surrounding code derives the four earlier path outputs
and links them to the actual owner-search state. -/
theorem to_seek_prior (live : Live entry q mark (withMemory entry q P) (n+1) (b+1) st old)
    (stable : Stable P A) (support : ∀ x, A x → RingRows.Storage x)
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (high : Stores.Menu.High (initialState legacy2752 .sign input) old)
    (select : Digest.select mark st.1 a = some p)
    (pay : Paying old s (2^25 - (n+1)) a p)
    (heap : HT3.Children old)
    (calls : PathCalls q budget A old p n b) :
    Piece image q (fun t =>
      (∃ d w, AttachedEntry entry q old d n b a p ∧ Search A old d p n b w t ∧
        P (Bitmap.mem t) ∧ Nonempty (Records p a old d t)) ∨
      (∃ l, Retry entry q mark P n b st p l t)) s
      (allowance budget (RingRows.price (height p).value.toNat 44)) := by
  obtain ⟨d,u,_,_,path,_,_,hit,top,decode,table,frame,req⟩ :=
    begin_requests_framed stable.bounds live input high select pay heap
  have base := (pay.keep .x2 (by decide)).trans live.target.state
  have raw : s.getMem 4160 = a.extractLsb' 0 64 :=
    (pay.memory _).trans (live.ready.call.answer a 0 (by decide))
  obtain ⟨ht,idx⟩ := PathWire.owner_words pay.pc base decode pay.args raw
  unfold allowance
  refine before_steps path ?_
  refine calls.follow req live stable (fun t retry => .inr ⟨_,retry⟩) ?_
  intro v two req1
  have one : Request A old d p n b .ht1 v := req1
  refine calls.follow one live stable (fun t retry => .inr ⟨_,retry⟩) ?_
  intro z first req0
  have zero : Request A old d p n b .ht0 z := req0
  refine calls.follow zero live stable (fun t retry => .inr ⟨_,retry⟩) ?_
  intro w last done
  have ring : Ring A old d p n b w := done
  obtain ⟨t,run,seek,span⟩ := ring.seek_path q support
  let prior : Prior p d t := ⟨u,v,z,w,table,top,frame,two,first,last,span⟩
  refine run.piece (.inl ⟨d,w,hit,seek,seek.memory stable live.tables.2,⟨⟨prior,
    (PathWire.attached hit).trans prior.pads,?_,?_,?_,?_⟩⟩⟩)
  · exact (seek.fields _ (by unfold Fields; decide)).trans hit.coords.number
  · rw [seek.cursor,owner_cursor]
  · exact (seek.fields _ (by unfold Fields; decide)).trans ht
  · exact (seek.fields _ (by unfold Fields; decide)).trans idx

#print axioms PathCalls.follow
#print axioms to_seek_prior
end Alias29.U2752.Signer.Scan.Attached.Route
