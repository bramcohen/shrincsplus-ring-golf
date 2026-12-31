import SignMenuRouteComparison
import SignOwnerFirstPacket

/-! Close both outcomes of the first comparison. A hit appends one
record to the shared parent and returns to its resume PC. A miss
already placed that parent at seek with step two. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Place Mark)
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open Stores
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1600000
attribute [local irreducible] SaltWire.index SaltWire.hide RingRows.price

variable {A : Word → Prop} {old decoded s t v u w : MachineState} {p : Place} {n b : Nat}
  {entry : MachineState} {q : Hash} {a : BitVec 256} {mark : Mark}
  {P : Projection} {st : St} {budget : Layer → Nat}

theorem Frame.matched {h : Owner.Height} (support : ∀ x, A x → Retained x)
    (out : Owner.Joined h q s t) : Frame A s t := by
  intro x hx
  apply out.keep
  rcases hx with (retry|high)|history|extra|counter|fields
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at retry
    rcases retry with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · omega
  · unfold Bitmap.Region at history; omega
  · have := support x extra
    unfold Retained at this; omega
  · simp only [Counter,List.mem_cons,List.not_mem_nil,or_false] at counter
    rcases counter with rfl|rfl|rfl|rfl|rfl <;> decide
  · rcases fields with data|data|rfl
    · omega
    · omega
    · decide

theorem FirstTrace.parentData (r : FirstTrace A old decoded p n b q s v t) :
    Owner.ParentData (height p) t := by
  obtain ⟨x,l,_,keep,visit,out⟩ := r.trace
  have data := r.search.installed.parentData.keep (t := x) (fun z _ => congrFun keep.mem z)
  exact data.menu visit.entry out le_rfl

theorem Second.parentData (r : Second A old decoded p n b q s v t) :
    Owner.ParentData (height p) t := by
  obtain ⟨z,y,k,first,_,visit,out,_⟩ := r.trace
  have data := first.parentData.keep (t := y) (fun x hx => visit.mem _ hx.2.2)
  exact data.menu visit.entry out (by cases height p <;> decide)

structure Unmatched (h : Owner.Height) (s : MachineState) : Prop where
  pc : s.pc = h.seek
  node : s.getReg .x4 = h.parentPtr
  pass : s.getReg .x7 = 0
  twin : s.getReg .x26 = 0
  step : s.getMem (h.parentPtr+24) = 2
  diff : TopSeek.label s h.leftRecord ≠ TopSeek.label s h.rightRecord

theorem Comparison.prepare (c : Comparison A old decoded p n b q s v t) :
    Owner.PairCall (height p) q (decoded.getMem 4320) t ∨ Unmatched (height p) t := by
  obtain ⟨w,second,_,comp,_⟩ := c.trace
  obtain ⟨z,y,k,first,_,visit,right,back⟩ := second.trace
  obtain ⟨x,l,_,_,_,left⟩ := first.trace
  have pass := (comp.regs _ (by decide)).trans back.pass
  have twin := (comp.regs _ (by decide)).trans back.twin
  rcases comp.branch with ⟨eq,pc,lo,hi,_⟩|⟨diff,pc,step⟩
  · have data := second.parentData.keep (t := t) (fun x hx => comp.mem _ hx.2.2)
    have pos : y.getMem 4320 = decoded.getMem 4320 :=
      (right.fixed visit.entry _ (by decide)).symm.trans (second.fields _ (by unfold Fields; decide))
    have packet := comp.inputs data left right back eq lo hi
    rw [pos] at packet
    exact .inl ⟨pc,comp.parent,pass,twin,lo,hi,comp.ready back right.ports eq,data,packet⟩
  · refine .inr ⟨pc,comp.parent,pass,twin,step,?_⟩
    unfold TopSeek.label TopSeek.word
    rw [comp.outside _ (by cases height p <;> decide),comp.outside _ (by cases height p <;> decide)]
    exact diff

structure FirstPair (A : Word → Prop) (old decoded : MachineState) (p : Place)
    (n b : Nat) (q : Hash) (s v t : MachineState) : Prop extends Saved A old decoded p n b t where
  outcome : (Comparison A old decoded p n b q s v t ∧ Unmatched (Route.height p) t) ∨
    ∃ w k, Comparison A old decoded p n b q s v w ∧
      Owner.PairCall (Route.height p) q (decoded.getMem 4320) w ∧
      k ≤ 65 ∧ FixedSegment image q (Eq t) w 1 k ∧ Owner.Joined (Route.height p) q w t
  cursor : t.getMem 0x1908 = HT3.dst (Route.cursor p .ht0 + depth p .ht0)
  remaining : ∀ o, 1 < o → o < (Route.height p).count → Menu.Clear o t

theorem Comparison.firstPair (c : Comparison A old decoded p n b q s v w)
    (support : ∀ x, A x → Retained x) :
    Piece image q (FirstPair A old decoded p n b q s v) w 1 := by
  rcases c.prepare with input|miss
  · obtain ⟨t,k,lim,run,out⟩ := input.run
    have step : Piece image q (Eq t) w 1 := ⟨k,run⟩
    refine PaidSign.Piece.bind (c := 0) step ?_
    rintro _ rfl
    have after := c.toSaved.move (Frame.matched support out) (out.inserted.controls.2.1.trans c.base)
    refine ⟨0,.next ⟨after,.inr ⟨w,k,c,input,lim,run,out⟩,
      (out.keep _ (by decide)).trans c.cursor,?_⟩⟩
    intro o pos bound j hj
    have limit : (height p).count ≤ 64 := by cases height p <;> decide
    refine (out.keep _ (.inr (.inl ?_))).trans (c.remaining o pos bound j hj)
    rw [Menu.flag,Menu.ptr,atByte,BitVec.toNat_add,BitVec.toNat_ofNat,
      show (56 : Word).toNat = 56 from rfl,Nat.mod_eq_of_lt
      (show 0x80000 + 64*(128*o+j) < 2^64 by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  · exact ⟨0,.weaken (.next ⟨c.toSaved,.inl ⟨c,miss⟩,c.cursor,c.remaining⟩) (by decide) le_rfl⟩

theorem Search.firstPair (r : Search A old decoded p n b s v) (q : Hash)
    (support : ∀ x, A x → Retained x) :
    Piece image q (FirstPair A old decoded p n b q s v) v 99 :=
  (r.compare q support).bind (c := 1) (fun _ c => c.firstPair support)

theorem Ring.firstPair (r : Ring A old decoded p n b s) (q : Hash)
    (bounds : ∀ x, A x → Retained x) (support : ∀ x, A x → RingRows.Storage x) :
    Piece image q (fun t => ∃ v, FirstPair A old decoded p n b q s v t) s
      (RingRows.price (height p).value.toNat 44 + 99) := by
  obtain ⟨v,path,seek⟩ := r.seek_storage q support
  refine (path.piece (post := Eq v) rfl).bind ?_
  rintro _ rfl
  refine PaidSign.Piece.bind (c := 0) (seek.firstPair q bounds) ?_
  exact fun _ done => ⟨0,.next ⟨_,done⟩⟩

theorem to_first_pair (live : Live entry q mark (withMemory entry q P) (n+1) (b+1) st old)
    (stable : Stable P A) (support : ∀ x, A x → RingRows.Storage x)
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (high : Stores.Menu.High (initialState legacy2752 .sign input) old)
    (select : Digest.select mark st.1 a = some p)
    (pay : Paying old s (2^25 - (n+1)) a p)
    (heap : HT3.Children old)
    (calls : Calls q budget A old p n b) :
    Piece image q (fun t =>
      (∃ d w v, AttachedEntry entry q old d n b a p ∧ FirstPair A old d p n b q w v t ∧
        P (Bitmap.mem t)) ∨ (∃ l, Retry entry q mark P n b st p l t)) s
      (allowance budget (RingRows.price (height p).value.toNat 44 + 99)) := by
  refine visit live stable input high select pay heap calls (fun l _ out => .inr ⟨l,out⟩) ?_
  intro d w hit r
  refine PaidSign.Piece.bind (c := 0) (r.firstPair q stable.bounds support) ?_
  rintro t ⟨v,last⟩
  have data : P (Bitmap.mem t) :=
    stable.keep _ _ live.tables.2 (fun x hx => last.extra x.val hx)
  exact ⟨0,.next (.inl ⟨d,w,v,hit,last,data⟩)⟩

#print axioms Comparison.prepare
#print axioms Search.firstPair
#print axioms to_first_pair
end Alias29.U2752.Signer.Scan.Attached.Route
