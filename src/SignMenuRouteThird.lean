import SignMenuThirdReturn

/-! A separate continuation executes the third owner menu and resumes
the first pass. It charges the selected half-cache flags plus the
root HASH, with a uniform upper bound of 49 additional blocks. -/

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


open Owner (Height Target)

structure Third (A : Word → Prop) (old decoded : MachineState) (p : Place)
    (n b : Nat) (q : Hash) (s v t : MachineState) : Prop extends Saved A old decoded p n b t where
  trace : ∃ x w u k f z len o, AfterPair A old decoded p n b q s v x ∧
    NextVisit (Route.height p) x w k f z len o ∧
    MenuMiss.Path q w u (OwnerMenu.halves w f z len) ∧ u.pc = 0x6f60 ∧
    MenuMiss.Path q u t 1 ∧ OwnerMenu.Result q w u t (Route.height p).tip f z len ∧
    ThirdReturn (Route.height p) f z len o t
  walkFrame : WalkFrame A v t
  cursor : t.getMem 0x1908 = HT3.dst (Route.cursor p .ht0 + depth p .ht0)
  remaining : ∀ o, 2 < o → o < (Route.height p).count → Menu.Clear o t

private theorem ownerBound {h : Height} {x : Word} {k f z len o : Nat}
    (a : Target h x k f z len o) : o ≤ 2 := by cases a <;> decide

/-- The second visit to owner zero is charged from the cache as it
stands on reentry. The first visit to owner two is known to be cold. -/
theorem NextMenu.priced (r : NextMenu A old decoded p n b q s v t)
    (support : ∀ x, A x → Retained x) :
    ∃ x k f z len o, NextVisit (height p) x t k f z len o ∧
      Piece image q (Third A old decoded p n b q s v) t (Menu.price (OwnerMenu.args t f z len) t) := by
  obtain ⟨x,k,f,z,len,o,after,visit⟩ := r.previous
  obtain ⟨_,_,draw⟩ := after.previous
  obtain ⟨u,y,head,pc,tail,out⟩ := OwnerMenu.run q visit.entry
  have back := visit.returned draw out
  have work := head.trans tail
  have frame := WalkFrame.visit support visit.entry out
  have last : Third A old decoded p n b q s v y := by
    refine ⟨out.move visit.entry support r.toSaved,⟨x,t,u,k,f,z,len,o,after,visit,head,pc,tail,out,back⟩,
      r.walkFrame.trans frame,(out.cursor visit.entry).trans r.cursor,?_⟩
    intro i pos lim
    have count : (height p).count ≤ 64 := by cases height p <;> decide
    have own := ownerBound visit.target
    exact out.clear visit.entry (by omega) (by rw [visit.number]; omega) (r.remaining i (by omega) lim)
  refine ⟨x,k,f,z,len,o,visit,PaidSign.Piece.bind (c := 0) work ?_⟩
  rintro _ rfl
  exact ⟨0,.next last⟩

theorem NextMenu.third (r : NextMenu A old decoded p n b q s v t)
    (support : ∀ x, A x → Retained x) :
    Piece image q (Third A old decoded p n b q s v) t 49 := by
  obtain ⟨_,_,f,z,len,_,_,ordinary,path⟩ := r.priced support
  have := Menu.price_cases (OwnerMenu.args t f z len) t
  exact ⟨ordinary,path.weaken (by omega) le_rfl⟩

theorem Search.third (r : Search A old decoded p n b s v) (q : Hash)
    (support : ∀ x, A x → Retained x) :
    Piece image q (Third A old decoded p n b q s v) v 148 :=
  (r.nextMenu q support).bind (c := 49) (fun _ visit => visit.third support)

theorem to_third (live : Live entry q mark (withMemory entry q P) (n+1) (b+1) st old)
    (stable : Stable P A) (support : ∀ x, A x → RingRows.Storage x)
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (high : Stores.Menu.High (initialState legacy2752 .sign input) old)
    (select : Digest.select mark st.1 a = some p)
    (pay : Paying old s (2^25 - (n+1)) a p)
    (heap : HT3.Children old)
    (calls : Calls q budget A old p n b) :
    Piece image q (fun t =>
      (∃ d w v, AttachedEntry entry q old d n b a p ∧ Third A old d p n b q w v t ∧
        P (Bitmap.mem t)) ∨ (∃ l, Retry entry q mark P n b st p l t)) s
      (allowance budget (RingRows.price (height p).value.toNat 44 + 148)) := by
  have same : allowance budget (RingRows.price (height p).value.toNat 44 + 148) =
      allowance budget (RingRows.price (height p).value.toNat 44 + 99) + 49 := by
    unfold allowance
    omega
  rw [same]
  refine PaidSign.Piece.bind (to_next_menu live stable support input high select pay heap calls) ?_
  rintro _ (⟨d,w,v,hit,visit,_⟩|miss)
  · refine PaidSign.Piece.bind (c := 0) (visit.third stable.bounds) ?_
    intro t last
    have data : P (Bitmap.mem t) :=
      stable.keep _ _ live.tables.2 (fun x hx => last.extra x.val hx)
    exact ⟨0,.next (.inl ⟨d,w,v,hit,last,data⟩)⟩
  · exact ⟨0,.weaken (.next (.inr miss)) (by decide) le_rfl⟩

#print axioms NextMenu.priced
#print axioms Search.third
#print axioms to_third
end Alias29.U2752.Signer.Scan.Attached.Route
