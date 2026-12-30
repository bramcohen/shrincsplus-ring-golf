import SignOwnerMenuStorage
import SignOwnerFirstMenu

/-! Start at a retained owner search, descend to the first empty tip,
and return to its parent with the earlier scan data intact. -/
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
set_option maxHeartbeats 1100000
attribute [local irreducible] SaltWire.index SaltWire.hide RingRows.price

variable {A : Word → Prop} {old decoded s t v : MachineState} {p : Place} {n b : Nat}
  {entry : MachineState} {q : Hash} {a : BitVec 256} {mark : Mark}
  {P : Projection} {st : St} {budget : Layer → Nat}

structure First (A : Word → Prop) (old decoded : MachineState) (p : Place)
    (n b : Nat) (q : Hash) (s v t : MachineState) : Prop extends Saved A old decoded p n b t where
  search : Search A old decoded p n b s v
  resumed : Owner.Resumed (Route.height p) q s t
  cursor : t.getMem 0x1908 = HT3.dst (Route.cursor p .ht0 + depth p .ht0)
  remaining : ∀ o, 0 < o → o < (Route.height p).count → Menu.Clear o t
  below : ∀ x : Word, 0x2060 ≤ x.toNat → x.toNat < 0x80000 → t.getMem x = v.getMem x
  flags : ∀ x : Word, 0x82000 ≤ x.toNat → x.toNat < 0x100000 → t.getMem x = v.getMem x

theorem Search.descend (r : Search A old decoded p n b s v) :
    ∃ w, Steps image v (height p).descent (height p).descent w ∧ TopSeek.Kept v w ∧
      Owner.FirstVisit (height p) s w := by
  obtain ⟨w,run,tip,keep⟩ := r.seek.seek.first_tip r.installed
  have params := r.parameters.keep (t := w) (fun x _ => congrFun keep.mem x)
    (congrFun keep.mem _)
  have count : 0 < (height p).count := by cases height p <;> decide
  exact ⟨w,run,keep,tip,⟨v,r.seek,keep⟩,params,
    tip.entry ((keep.regs _ (by decide)).trans r.base) params,
    fun i hi => (congrFun keep.mem _).trans (r.seek.clear _ count i hi)⟩

/-- Retain the exact first tip and HASH root setup so that later
descents can reuse the installed neighboring frames. -/
structure FirstTrace (A : Word → Prop) (old decoded : MachineState) (p : Place)
    (n b : Nat) (q : Hash) (s v t : MachineState) : Prop
    extends First A old decoded p n b q s v t where
  trace : ∃ w u, Steps image v (Route.height p).descent (Route.height p).descent w ∧ TopSeek.Kept v w ∧
    Owner.FirstVisit (Route.height p) s w ∧
    OwnerMenu.Result q w u t (Route.height p).tip (Route.height p).firstFrame (Route.height p).firstList 0

theorem Search.first_trace (r : Search A old decoded p n b s v) (q : Hash)
    (support : ∀ x, A x → Retained x) :
    Piece image q (FirstTrace A old decoded p n b q s v) v 49 := by
  obtain ⟨w,step,keep,start⟩ := r.descend
  have prior := r.toSaved.move (t := w) (fun x _ => congrFun keep.mem x) start.entry.ports.state
  have menu := OwnerMenu.priced q start.entry
  rw [start.price] at menu
  have paid : Piece image q (FirstTrace A old decoded p n b q s v) w 49 := by
    refine PaidSign.Piece.bind (c := 0) menu ?_
    rintro t ⟨u,out⟩
    have number : OwnerTip.read w ((height p).firstFrame+40) = 0 := start.tip.empty.number
    have bound : (height p).count ≤ 64 := by cases height p <;> decide
    refine ⟨0,.next ⟨⟨out.move start.entry support prior,r,start.resume out,
      (out.cursor start.entry).trans ((congrFun keep.mem _).trans r.cursor),?_,?_,?_⟩,w,u,step,keep,start,out⟩⟩
    · intro o pos lim
      exact out.clear start.entry (by omega) (by omega)
        (fun i hi => (congrFun keep.mem _).trans (r.seek.clear o lim i hi))
    · intro x lo hi
      exact (out.fixed start.entry x (by omega)).trans (congrFun keep.mem x)
    · intro x lo hi
      let o := (x.toNat - 0x80000) / 8192
      have ho : o < 64 := by unfold o; omega
      have ne : o ≠ OwnerTip.read w ((height p).firstFrame+40) := by unfold o; omega
      exact (out.other start.entry ho ne x (by unfold MenuMiss.menu o; omega)
        (by unfold MenuMiss.menu o; omega)).trans (congrFun keep.mem x)
  obtain ⟨_,tail⟩ := paid
  exact ⟨_,.steps step tail⟩

theorem Search.first (r : Search A old decoded p n b s v) (q : Hash)
    (support : ∀ x, A x → Retained x) :
    Piece image q (First A old decoded p n b q s v) v 49 := by
  refine PaidSign.Piece.bind (c := 0) (r.first_trace q support) ?_
  exact fun _ done => ⟨0,.next done.toFirst⟩

theorem First.memory (r : First A old decoded p n b q s v t)
    (stable : Stable P A) (data : P (Bitmap.mem old)) : P (Bitmap.mem t) :=
  stable.keep _ _ data (fun x hx => r.extra x.val hx)

theorem Ring.first (r : Ring A old decoded p n b s) (q : Hash)
    (bounds : ∀ x, A x → Retained x) (support : ∀ x, A x → RingRows.Storage x) :
    Piece image q (fun t => ∃ v, First A old decoded p n b q s v t) s
      (RingRows.price (height p).value.toNat 44 + 49) := by
  obtain ⟨v,path,seek⟩ := r.seek_storage q support
  refine (path.piece (post := Eq v) rfl).bind ?_
  rintro _ rfl
  refine PaidSign.Piece.bind (c := 0) (seek.first q bounds) ?_
  exact fun _ done => ⟨0,.next ⟨_,done⟩⟩

theorem to_first (live : Live entry q mark (withMemory entry q P) (n+1) (b+1) st old)
    (stable : Stable P A) (support : ∀ x, A x → RingRows.Storage x)
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (high : Stores.Menu.High (initialState legacy2752 .sign input) old)
    (select : Digest.select mark st.1 a = some p)
    (pay : Paying old s (2^25 - (n+1)) a p)
    (heap : HT3.Children old)
    (calls : Calls q budget A old p n b) :
    Piece image q (fun t =>
      (∃ d w v, AttachedEntry entry q old d n b a p ∧ First A old d p n b q w v t ∧
        P (Bitmap.mem t)) ∨ (∃ l, Retry entry q mark P n b st p l t)) s
      (allowance budget (RingRows.price (height p).value.toNat 44 + 49)) := by
  refine visit live stable input high select pay heap calls (fun l _ out => .inr ⟨l,out⟩) ?_
  intro d w hit r
  refine PaidSign.Piece.bind (c := 0) (r.first q stable.bounds support) ?_
  rintro _ ⟨v,last⟩
  exact ⟨0,.next (.inl ⟨d,w,v,hit,last,last.memory stable live.tables.2⟩)⟩

#print axioms Search.descend
#print axioms Search.first_trace
#print axioms Search.first
#print axioms Ring.first
#print axioms to_first
end Alias29.U2752.Signer.Scan.Attached.Route
