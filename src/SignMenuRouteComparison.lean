import SignMenuRouteSecond
import SignOwnerComparison

/-! Compare the labels installed by the first two cold calls, retain
the scan state on either branch and expose the operand order when
the machine dispatches to the matched-pair handler. -/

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

variable {A : Word → Prop} {old decoded s t v u w : MachineState} {p : Place} {n b : Nat}
  {entry : MachineState} {q : Hash} {a : BitVec 256} {mark : Mark}
  {P : Projection} {st : St} {budget : Layer → Nat}

def tag (q : Hash) (s u : MachineState) (f a : Nat) :=
  Cached.low (OwnerMenu.reply q s u f a 0) &&& 255#64

private theorem tags {h : Owner.Height} {x y l r : MachineState}
    (left : OwnerMenu.Result q x l s h.tip h.firstFrame h.firstList 0)
    (right : OwnerMenu.Result q y r t h.tip h.secondFrame h.secondList 0)
    (back : Owner.RightReturn h s t) :
    TopSeek.label t h.leftRecord = tag q x l h.firstFrame h.firstList ∧
    TopSeek.label t h.rightRecord = tag q y r h.secondFrame h.secondList := by
  have keep : TopSeek.label t h.leftRecord = TopSeek.label s h.leftRecord := by
    rw [TopSeek.label,TopSeek.word,back.left _ (by cases h <;> decide) (by cases h <;> decide)]
    rfl
  rw [keep]
  constructor
  · apply BitVec.eq_of_toNat_eq
    exact (Owner.word_read h.leftRecordSpan.1 s 24).trans left.label
  · apply BitVec.eq_of_toNat_eq
    exact (Owner.word_read h.rightRecordSpan.1 t 24).trans right.label

/-- Each tag comes from the actual menu entry and corresponding root
HASH setup. A match reaches the pair call with the older record on
the left. A miss returns to seek with the parent step advanced. -/
def Dispatch (h : Owner.Height) (q : Hash) (s t : MachineState) :=
  ∃ x l w y r, OwnerMenu.Result q x l w h.tip h.firstFrame h.firstList 0 ∧
    OwnerMenu.Result q y r s h.tip h.secondFrame h.secondList 0 ∧
    let a := tag q x l h.firstFrame h.firstList
    let b := tag q y r h.secondFrame h.secondList
    TopSeek.label s h.leftRecord = a ∧ TopSeek.label s h.rightRecord = b ∧
    ((a = b ∧ t.pc = TopSeek.loc h.seek 90 ∧ TopHash.PairReady t ∧
      t.getReg .x17 = h.leftRecord ∧ t.getReg .x18 = h.rightRecord) ∨
     (a ≠ b ∧ t.pc = h.seek ∧ t.getMem (h.parentPtr+24) = 2))

theorem Second.dispatch (r : Second A old decoded p n b q s v w)
    (c : Owner.Compared (height p) w t) : Dispatch (height p) q w t := by
  obtain ⟨z,y,k,first,_,_,right,back⟩ := r.trace
  obtain ⟨x,l,_,_,_,left⟩ := first.trace
  obtain ⟨a,b⟩ := tags left right back
  refine ⟨x,l,z,y,k,left,right,a,b,?_⟩
  rcases c.branch with ⟨eq,pc,lo,hi,_⟩|⟨ne,pc,step⟩
  · exact .inl ⟨a.symm.trans (eq.trans b),pc,c.ready back right.ports eq,lo,hi⟩
  · exact .inr ⟨fun eq => ne (a.trans (eq.trans b.symm)),pc,step⟩

structure Comparison (A : Word → Prop) (old decoded : MachineState) (p : Place)
    (n b : Nat) (q : Hash) (s v t : MachineState) : Prop extends Saved A old decoded p n b t where
  trace : ∃ w, Second A old decoded p n b q s v w ∧ Steps image w 25 25 t ∧
    Owner.Compared (Route.height p) w t ∧ Dispatch (Route.height p) q w t
  cursor : t.getMem 0x1908 = HT3.dst (Route.cursor p .ht0 + depth p .ht0)
  remaining : ∀ o, 1 < o → o < (Route.height p).count → Menu.Clear o t

theorem Second.compare (r : Second A old decoded p n b q s v w)
    (support : ∀ x, A x → Retained x) :
    ∃ t, Steps image w 25 25 t ∧ Comparison A old decoded p n b q s v t := by
  obtain ⟨_,_,_,_,_,_,_,back⟩ := r.trace
  obtain ⟨t,steps,c⟩ := back.compare
  have keep := r.toSaved.move (Frame.outside support c.outside) ((c.regs _ (by decide)).trans r.base)
  refine ⟨_,steps,keep,⟨_,r,steps,c,r.dispatch c⟩,(c.outside _ (by decide)).trans r.cursor,?_⟩
  intro o pos lim j hj
  have bound : (height p).count ≤ 64 := by cases height p <;> decide
  refine (c.outside _ (.inl ?_)).trans (r.remaining o pos lim j hj)
  rw [Menu.flag,Menu.ptr,atByte,BitVec.toNat_add,BitVec.toNat_ofNat,
    show (56 : Word).toNat = 56 from rfl,Nat.mod_eq_of_lt
    (show 0x80000 + 64*(128*o+j) < 2^64 by omega),Nat.mod_eq_of_lt (by omega)]
  omega

theorem Search.compare (r : Search A old decoded p n b s v) (q : Hash)
    (support : ∀ x, A x → Retained x) :
    Piece image q (Comparison A old decoded p n b q s v) v 98 := by
  refine PaidSign.Piece.bind (c := 0) (r.second q support) ?_
  intro w second
  obtain ⟨_,step,out⟩ := second.compare support
  exact ⟨_,.steps step (.next out)⟩

theorem to_comparison (live : Live entry q mark (withMemory entry q P) (n+1) (b+1) st old)
    (stable : Stable P A) (support : ∀ x, A x → RingRows.Storage x)
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (high : Stores.Menu.High (initialState legacy2752 .sign input) old)
    (select : Digest.select mark st.1 a = some p)
    (pay : Paying old s (2^25 - (n+1)) a p)
    (heap : HT3.Children old)
    (calls : Calls q budget A old p n b) :
    Piece image q (fun t =>
      (∃ d w v, AttachedEntry entry q old d n b a p ∧ Comparison A old d p n b q w v t ∧
        P (Bitmap.mem t)) ∨ (∃ l, Retry entry q mark P n b st p l t)) s
      (allowance budget (RingRows.price (height p).value.toNat 44 + 98)) := by
  refine PaidSign.Piece.bind (c := 0)
    (to_second live stable support input high select pay heap calls) ?_
  rintro _ (⟨d,w,v,hit,second,_⟩|miss)
  · obtain ⟨t,step,out⟩ := second.compare stable.bounds
    have data : P (Bitmap.mem t) :=
      stable.keep _ _ live.tables.2 (fun x hx => out.extra x.val hx)
    exact ⟨_,.steps step (.next (.inl ⟨d,w,v,hit,out,data⟩))⟩
  · exact ⟨0,.next (.inr miss)⟩

#print axioms Second.compare
#print axioms Search.compare
#print axioms to_comparison
end Alias29.U2752.Signer.Scan.Attached.Route
