import SignOwnerNewTip

/-! The first pair and its next complete menu entry fit the same
99-block owner allowance. The exact ordinary steps are retained for
both child selections. -/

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


open Owner (Height Target NextReady)

structure NextVisit (h : Height) (s t : MachineState) (k f z len o : Nat) : Prop
    extends TopSeek.Kept s t where
  target : Target h (s.getReg .x4) k f z len o
  path : Steps image s k k t
  ready : NextReady h t
  entry : OwnerMenu.Entry t h.tip f z len
  number : OwnerTip.read t (f+40) = o
  root : t.getReg .x6 = 0x101040
  pass : t.getReg .x7 = 0
  twin : t.getReg .x26 = 0
  cold : o = 2 → Menu.price (OwnerMenu.args t f z len) t = 49

structure NextMenu (A : Word → Prop) (old decoded : MachineState) (p : Place)
    (n b : Nat) (q : Hash) (s v t : MachineState) : Prop extends Saved A old decoded p n b t where
  previous : ∃ w k f z len o, AfterPair A old decoded p n b q s v w ∧
    NextVisit (Route.height p) w t k f z len o
  walkFrame : WalkFrame A v t
  cursor : t.getMem 0x1908 = HT3.dst (Route.cursor p .ht0 + depth p .ht0)
  remaining : ∀ o, 1 < o → o < (Route.height p).count → Menu.Clear o t

private theorem targetBound {h : Height} {x : Word} {k f z len o : Nat}
    (a : Target h x k f z len o) : k ≤ 24 := by cases a <;> decide

theorem AfterPair.nextMenu (r : AfterPair A old decoded p n b q s v t) :
    ∃ u k, k ≤ 24 ∧ Steps image t k k u ∧ NextMenu A old decoded p n b q s v u := by
  obtain ⟨_,_,draw⟩ := r.previous
  have pick : t.getReg .x4 = atByte (height p).firstFrame ∨
      t.getReg .x4 = (height p).parentPtr+64 := by
    rcases draw.choice with ⟨_,_,x,_⟩|⟨_,_,x,_⟩
    · exact .inl x
    · exact .inr x
  obtain ⟨u,k,f,z,len,o,target,step,pc,ptr,keep⟩ :=
    r.nextReady.reach draw.pc draw.root draw.pass pick
  have frame : WalkFrame A t u := .kept keep
  have saved := r.toSaved.move frame.frame (frame.base.trans r.base)
  have clear (i : Nat) (hi : 1 < i) (lim : i < (height p).count) : Menu.Clear i u :=
    fun j hj => (congrFun keep.mem _).trans (r.remaining i hi lim j hj)
  have ready := r.nextReady.kept keep
  obtain ⟨enter,num⟩ := target.entry ready pc ptr saved.parameters
  refine ⟨u,k,targetBound target,step,saved,⟨t,k,f,z,len,o,r,keep,target,step,ready,enter,num,
    (keep.regs _ (by decide)).trans draw.root,(keep.regs _ (by decide)).trans draw.pass,
    (keep.regs _ (by decide)).trans draw.twin,?_⟩,r.walkFrame.trans frame,
    (congrFun keep.mem _).trans r.cursor,clear⟩
  intro own
  apply Menu.Clear.price _ enter.valid saved.parameters
  simp only [OwnerMenu.args,num,own]
  exact clear 2 (by decide) (by cases height p <;> decide)

theorem Search.nextMenu (r : Search A old decoded p n b s v) (q : Hash)
    (support : ∀ x, A x → Retained x) :
    Piece image q (NextMenu A old decoded p n b q s v) v 99 := by
  refine PaidSign.Piece.bind (c := 0) (r.afterPair q support) ?_
  intro t after
  obtain ⟨_,_,_,step,out⟩ := after.nextMenu
  exact ⟨_,.steps step (.next out)⟩

theorem to_next_menu (live : Live entry q mark (withMemory entry q P) (n+1) (b+1) st old)
    (stable : Stable P A) (support : ∀ x, A x → RingRows.Storage x)
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (high : Stores.Menu.High (initialState legacy2752 .sign input) old)
    (select : Digest.select mark st.1 a = some p)
    (pay : Paying old s (2^25 - (n+1)) a p)
    (heap : HT3.Children old)
    (calls : Calls q budget A old p n b) :
    Piece image q (fun t =>
      (∃ d w v, AttachedEntry entry q old d n b a p ∧ NextMenu A old d p n b q w v t ∧
        P (Bitmap.mem t)) ∨ (∃ l, Retry entry q mark P n b st p l t)) s
      (allowance budget (RingRows.price (height p).value.toNat 44 + 99)) := by
  refine PaidSign.Piece.bind (c := 0)
    (to_after_pair live stable support input high select pay heap calls) ?_
  rintro _ (⟨d,w,v,hit,after,_⟩|miss)
  · obtain ⟨t,_,_,step,last⟩ := after.nextMenu
    have data : P (Bitmap.mem t) :=
      stable.keep _ _ live.tables.2 (fun x hx => last.extra x.val hx)
    exact ⟨_,.steps step (.next (.inl ⟨d,w,v,hit,last,data⟩))⟩
  · exact ⟨0,.next (.inr miss)⟩

#print axioms AfterPair.nextMenu
#print axioms Search.nextMenu
#print axioms to_next_menu
end Alias29.U2752.Signer.Scan.Attached.Route
