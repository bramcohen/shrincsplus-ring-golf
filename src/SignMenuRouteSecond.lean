import SignMenuRouteFirst
import SignOwnerPair

/-! The first two owner menus from a retained search. Both have
empty lists and both start from cleared cache slices. The intervening
ordinary instructions change only the parent's step and cursor. -/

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
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
attribute [local irreducible] SaltWire.index SaltWire.hide RingRows.price

variable {A : Word → Prop} {old decoded s t v u w z : MachineState} {p : Place} {n b : Nat}
  {entry : MachineState} {q : Hash} {a : BitVec 256} {mark : Mark}
  {P : Projection} {st : St} {budget : Layer → Nat}

theorem Frame.outside (support : ∀ x, A x → Retained x)
    (same : ∀ x : Word, x.toNat < 0x101000 ∨ 0x103000 ≤ x.toNat → t.getMem x = s.getMem x) :
    Frame A s t := by
  intro x hx
  apply same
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

theorem FirstTrace.freshPair (r : FirstTrace A old decoded p n b q s v t) :
    Owner.FreshPair (height p) t := by
  obtain ⟨w,u,_,k,a,out⟩ := r.trace
  have pair := r.search.installed.freshPair.keep (t := w) (fun x _ => congrFun k.mem x)
  exact pair.after_menu a.entry out

structure Second (A : Word → Prop) (old decoded : MachineState) (p : Place)
    (n b : Nat) (q : Hash) (s v t : MachineState) : Prop extends Saved A old decoded p n b t where
  trace : ∃ w z u, FirstTrace A old decoded p n b q s v w ∧ Steps image w 45 45 z ∧
    Owner.SecondVisit (Route.height p) w z ∧
    OwnerMenu.Result q z u t (Route.height p).tip (Route.height p).secondFrame (Route.height p).secondList 0 ∧
    Owner.RightReturn (Route.height p) w t
  cursor : t.getMem 0x1908 = HT3.dst (Route.cursor p .ht0 + depth p .ht0)
  remaining : ∀ o, 1 < o → o < (Route.height p).count → Menu.Clear o t
  below : ∀ x : Word, 0x2060 ≤ x.toNat → x.toNat < 0x80000 → t.getMem x = v.getMem x
  flags : ∀ x : Word, 0x84000 ≤ x.toNat → x.toNat < 0x100000 → t.getMem x = v.getMem x

theorem FirstTrace.done (r : FirstTrace A old decoded p n b q s v w)
    (support : ∀ x, A x → Retained x) (steps : Steps image w 45 45 z)
    (a : Owner.SecondVisit (height p) w z)
    (out : OwnerMenu.Result q z u t (height p).tip (height p).secondFrame (height p).secondList 0) :
    Second A old decoded p n b q s v t := by
  have prior := r.toSaved.move (Frame.outside support a.outside) a.entry.ports.state
  have number := a.adjacent.number
  have bound : (height p).count ≤ 64 := by cases height p <;> decide
  refine ⟨out.move a.entry support prior,⟨w,z,u,r,steps,a,out,a.resume r.resumed out⟩,
    (out.cursor a.entry).trans ((a.outside _ (by decide)).trans r.cursor),?_,?_,?_⟩
  · intro o pos lim
    exact out.clear a.entry (by omega) (by omega)
      (a.toIncrement.clear (by omega) (r.remaining o (by omega) lim))
  · intro x lo hi
    exact (out.fixed a.entry x (by omega)).trans ((a.outside _ (by omega)).trans (r.below x lo hi))
  · intro x lo hi
    let o := (x.toNat - 0x80000) / 8192
    have ho : o < 64 := by unfold o; omega
    have ne : o ≠ OwnerTip.read z ((height p).secondFrame+40) := by unfold o; omega
    exact (out.other a.entry ho ne x (by unfold MenuMiss.menu o; omega)
      (by unfold MenuMiss.menu o; omega)).trans
      ((a.outside _ (by omega)).trans (r.flags x (by omega) hi))

theorem FirstTrace.second (r : FirstTrace A old decoded p n b q s v w)
    (support : ∀ x, A x → Retained x) :
    Piece image q (Second A old decoded p n b q s v) w 49 := by
  obtain ⟨z,steps,a⟩ := r.resumed.second r.freshPair
  have clear := r.remaining 1 (by decide) (by cases height p <;> decide)
  have menu := OwnerMenu.priced q a.entry
  rw [a.price clear] at menu
  have call : Piece image q (Second A old decoded p n b q s v) z 49 := by
    refine PaidSign.Piece.bind (c := 0) menu ?_
    rintro _ ⟨_,out⟩
    exact ⟨0,.next (r.done support steps a out)⟩
  obtain ⟨_,tail⟩ := call
  exact ⟨_,.steps steps tail⟩

theorem Search.second (r : Search A old decoded p n b s v) (q : Hash)
    (support : ∀ x, A x → Retained x) :
    Piece image q (Second A old decoded p n b q s v) v 98 :=
  (r.first_trace q support).bind (c := 49) (fun _ first => first.second support)

theorem Second.memory (r : Second A old decoded p n b q s v t)
    (stable : Stable P A) (data : P (Bitmap.mem old)) : P (Bitmap.mem t) :=
  stable.keep _ _ data (fun x hx => r.extra x.val hx)

theorem Ring.second (r : Ring A old decoded p n b s) (q : Hash)
    (bounds : ∀ x, A x → Retained x) (support : ∀ x, A x → RingRows.Storage x) :
    Piece image q (fun t => ∃ v, Second A old decoded p n b q s v t) s
      (RingRows.price (height p).value.toNat 44 + 98) := by
  obtain ⟨v,path,seek⟩ := r.seek_storage q support
  refine (path.piece (post := Eq v) rfl).bind ?_
  rintro _ rfl
  refine PaidSign.Piece.bind (c := 0) (seek.second q bounds) ?_
  exact fun _ done => ⟨0,.next ⟨_,done⟩⟩

theorem to_second (live : Live entry q mark (withMemory entry q P) (n+1) (b+1) st old)
    (stable : Stable P A) (support : ∀ x, A x → RingRows.Storage x)
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (high : Stores.Menu.High (initialState legacy2752 .sign input) old)
    (select : Digest.select mark st.1 a = some p)
    (pay : Paying old s (2^25 - (n+1)) a p)
    (heap : HT3.Children old)
    (calls : Calls q budget A old p n b) :
    Piece image q (fun t =>
      (∃ d w v, AttachedEntry entry q old d n b a p ∧ Second A old d p n b q w v t ∧
        P (Bitmap.mem t)) ∨ (∃ l, Retry entry q mark P n b st p l t)) s
      (allowance budget (RingRows.price (height p).value.toNat 44 + 98)) := by
  refine visit live stable input high select pay heap calls (fun l _ out => .inr ⟨l,out⟩) ?_
  intro d w hit r
  refine PaidSign.Piece.bind (c := 0) (r.second q stable.bounds support) ?_
  rintro _ ⟨v,last⟩
  exact ⟨0,.next (.inl ⟨d,w,v,hit,last,last.memory stable live.tables.2⟩)⟩

#print axioms Search.second
#print axioms Ring.second
#print axioms to_second
end Alias29.U2752.Signer.Scan.Attached.Route
