import SignOwnerNextSeek
import SignMenuWalkFrame

/-! Continue past the first comparison without another query. On a
miss, seek returns to the first owner. On a hit, the new parent
record is the grandparent's first draw, so seek next selects the
sibling subtree. -/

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
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
attribute [local irreducible] SaltWire.index SaltWire.hide RingRows.price

variable {A : Word → Prop} {old decoded s t v u w : MachineState} {p : Place} {n b : Nat}
  {entry : MachineState} {q : Hash} {a : BitVec 256} {mark : Mark}
  {P : Projection} {st : St} {budget : Layer → Nat}

open Owner (Height Fork)

theorem Comparison.fork (c : Comparison A old decoded p n b q s v t) : Fork (height p) t := by
  obtain ⟨w,second,_,comp,_⟩ := c.trace
  obtain ⟨z,y,k,first,_,visit,right,_⟩ := second.trace
  obtain ⟨x,l,_,keep,enter,left⟩ := first.trace
  have a := first.search.installed.fork.keep (t := x) (fun x _ => congrFun keep.mem x)
  have b := a.menu enter.entry left le_rfl
  have d := b.keep (t := y) (fun x hx => visit.mem _ hx.2.2)
  have e := d.menu visit.entry right (by cases height p <;> decide)
  exact e.keep (fun x hx => comp.mem _ hx.2.2)

theorem Comparison.root (c : Comparison A old decoded p n b q s v t) :
    t.getReg .x6 = 0x101040 := by
  obtain ⟨_,second,_,comp,_⟩ := c.trace
  obtain ⟨_,_,_,_,_,_,_,back⟩ := second.trace
  exact (comp.regs _ (by decide)).trans back.root

structure Draw (h : Height) (s t : MachineState) : Prop where
  pc : t.pc = h.seek
  root : t.getReg .x6 = 0x101040
  pass : t.getReg .x7 = 0
  twin : t.getReg .x26 = 0
  regs : RegsPreserved TopSeek.scratch s t
  choice :
    (s.pc = h.seek ∧ Steps image s 18 18 t ∧ t.getReg .x4 = atByte h.firstFrame ∧
      t.getMem (h.parentPtr+24) = 2 ∧ t.mem = s.mem) ∨
    (s.pc = TopSeek.loc h.seek 18 ∧ Steps image s 39 39 t ∧ t.getReg .x4 = h.parentPtr+64 ∧
      t.getMem (h.grand+24) = 1 ∧ ∀ x, x ≠ h.grand+24 → t.getMem x = s.getMem x)

variable {h : Height}

theorem Draw.outside (a : Draw h s t) (x : Word)
    (hx : x.toNat < 0x101000 ∨ 0x103000 ≤ x.toNat) : t.getMem x = s.getMem x := by
  rcases a.choice with ⟨_,_,_,_,mem⟩|⟨_,_,_,_,mem⟩
  · exact congrFun mem x
  · apply mem
    intro eq
    rw [eq] at hx
    cases h <;> revert hx <;> decide

theorem Draw.path (a : Draw h s t) : ∃ k ≤ 39, Steps image s k k t := by
  rcases a.choice with ⟨_,go,_⟩|⟨_,go,_⟩
  · exact ⟨18,by decide,go⟩
  · exact ⟨39,le_rfl,go⟩

theorem Unmatched.draw (a : Unmatched h s) (fork : Fork h s) (root : s.getReg .x6 = 0x101040) :
    ∃ t, Draw h s t := by
  obtain ⟨t,run,pc,node,k⟩ := fork.parent.turn (h := h) a.pc a.node h.parentSpan root a.pass
    (by cases h <;> decide) (by cases h <;> decide) a.step (.inr rfl)
  exact ⟨t,pc,(k.regs _ (by decide)).trans root,(k.regs _ (by decide)).trans a.pass,
    (k.regs _ (by decide)).trans a.twin,k.regs,.inl ⟨a.pc,run,node.trans (by cases h <;> rfl),
      (congrFun k.mem _).trans a.step,k.mem⟩⟩

private theorem grand {pos : Word} (joined : Owner.Joined h q s t) (input : Owner.PairCall h q pos s)
    (fork : Fork h s) (inc : Owner.OuterStep h t u) : Owner.OpenNode u h.grand h.parentPtr := by
  apply fork.outer.keep
  intro k small
  have limits : 0x2060 ≤ h.grand.toNat ∧ h.grand.toNat+24 < h.parentPtr.toNat ∧
      h.parentPtr.toNat < h.parentRecord.toNat ∧ h.parentRecord.toNat < 2^64 := by cases h <;> decide
  have val : (h.grand+k).toNat = h.grand.toNat+k.toNat := BitVec.toNat_add_of_lt (by omega)
  have ne : h.grand+k ≠ h.grand+24 := by
    intro e
    rw [BitVec.add_right_inj] at e
    rw [e] at small
    exact absurd small (by decide)
  rw [inc.mem _ ne]
  exact joined.inserted.mem _ (.inr (by omega))
    (by rw [input.frame]; intro e; rw [e] at val; omega)
    (by rw [joined.dst]; omega) (by intro i hi; omega)

theorem after_insert {pos : Word} (joined : Owner.Joined h q s t) (input : Owner.PairCall h q pos s)
    (fork : Fork h s) (root : s.getReg .x6 = 0x101040) : ∃ u, Draw h t u := by
  obtain ⟨v,up,pc,ptr,inc⟩ := joined.advance input fork
  have base := (inc.regs _ (by decide)).trans ((joined.inserted.regs _ (by decide)).trans root)
  have mode := (inc.regs _ (by decide)).trans joined.pass
  obtain ⟨u,step,next,node,k⟩ := (grand joined input fork inc).turn (h := h)
    pc ptr h.grandSpan base mode (by cases h <;> decide) (by cases h <;> decide) inc.step (.inl rfl)
  have regs := inc.regs.trans k.regs (c := TopSeek.scratch) (fun _ h => h) (fun _ h => h)
  exact ⟨u,next,(k.regs _ (by decide)).trans base,(k.regs _ (by decide)).trans mode,
    (regs _ (by decide)).trans joined.twin,regs,
    .inr ⟨joined.pc,up.trans step,node,(congrFun k.mem _).trans inc.step,
      fun x ne => (congrFun k.mem x).trans (inc.mem x ne)⟩⟩

theorem FirstPair.draw (r : FirstPair A old decoded p n b q s v t) :
    ∃ u, Draw (height p) t u := by
  rcases r.outcome with ⟨c,miss⟩|⟨_,_,c,input,_,_,joined⟩
  · exact miss.draw c.fork c.root
  · exact after_insert joined input c.fork c.root

structure AfterPair (A : Word → Prop) (old decoded : MachineState) (p : Place)
    (n b : Nat) (q : Hash) (s v t : MachineState) : Prop extends Saved A old decoded p n b t where
  previous : ∃ w, FirstPair A old decoded p n b q s v w ∧ Draw (Route.height p) w t
  walkFrame : WalkFrame A v t
  cursor : t.getMem 0x1908 = HT3.dst (Route.cursor p .ht0 + depth p .ht0)
  remaining : ∀ o, 1 < o → o < (Route.height p).count → Menu.Clear o t

theorem FirstPair.follow (r : FirstPair A old decoded p n b q s v t)
    (support : ∀ x, A x → Retained x) :
    ∃ u k, k ≤ 39 ∧ Steps image t k k u ∧ AfterPair A old decoded p n b q s v u := by
  obtain ⟨u,draw⟩ := r.draw
  obtain ⟨k,bound,path⟩ := draw.path
  have frame := WalkFrame.outside support draw.regs draw.outside
  refine ⟨u,k,bound,path,r.toSaved.move frame.frame (frame.base.trans r.base),
    ⟨t,r,draw⟩,(r.walkFrame support).trans frame,(draw.outside _ (by decide)).trans r.cursor,?_⟩
  intro o pos lim j hj
  have size : (height p).count ≤ 64 := by cases height p <;> decide
  refine (draw.outside _ (.inl ?_)).trans (r.remaining o pos lim j hj)
  rw [Menu.flag,Menu.ptr,atByte,BitVec.toNat_add,BitVec.toNat_ofNat,
    show (56 : Word).toNat = 56 from rfl,Nat.mod_eq_of_lt
    (show 0x80000 + 64*(128*o+j) < 2^64 by omega),Nat.mod_eq_of_lt (by omega)]
  omega

theorem Search.afterPair (r : Search A old decoded p n b s v) (q : Hash)
    (support : ∀ x, A x → Retained x) :
    Piece image q (AfterPair A old decoded p n b q s v) v 99 := by
  refine PaidSign.Piece.bind (c := 0) (r.firstPair q support) ?_
  intro t first
  obtain ⟨_,_,_,step,out⟩ := first.follow support
  exact ⟨_,.steps step (.next out)⟩

theorem to_after_pair (live : Live entry q mark (withMemory entry q P) (n+1) (b+1) st old)
    (stable : Stable P A) (support : ∀ x, A x → RingRows.Storage x)
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (high : Stores.Menu.High (initialState legacy2752 .sign input) old)
    (select : Digest.select mark st.1 a = some p)
    (pay : Paying old s (2^25 - (n+1)) a p)
    (heap : HT3.Children old)
    (calls : Calls q budget A old p n b) :
    Piece image q (fun t =>
      (∃ d w v, AttachedEntry entry q old d n b a p ∧ AfterPair A old d p n b q w v t ∧
        P (Bitmap.mem t)) ∨ (∃ l, Retry entry q mark P n b st p l t)) s
      (allowance budget (RingRows.price (height p).value.toNat 44 + 99)) := by
  refine PaidSign.Piece.bind (c := 0)
    (to_first_pair live stable support input high select pay heap calls) ?_
  rintro _ (⟨d,w,v,hit,first,_⟩|miss)
  · obtain ⟨t,_,_,step,last⟩ := first.follow stable.bounds
    have data : P (Bitmap.mem t) :=
      stable.keep _ _ live.tables.2 (fun x hx => last.extra x.val hx)
    exact ⟨_,.steps step (.next (.inl ⟨d,w,v,hit,last,data⟩))⟩
  · exact ⟨0,.next (.inr miss)⟩

#print axioms FirstPair.draw
#print axioms Search.afterPair
#print axioms to_after_pair
end Alias29.U2752.Signer.Scan.Attached.Route
