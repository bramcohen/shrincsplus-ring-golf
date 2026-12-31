import SignOwnerHitLoop

/-! Apply the actual callback result to the live owner route. A winner
retains the typed records both at its offer and at the saved return
address. A saturated frame remains explicit for the next handler. -/

namespace Alias29.U2752.Signer.Scan.VisitData.FirstOffers
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open Stores Stores.OwnerOffer
open Stores.Owner.Heap.Seek
open Attached hiding count
open _root_.Alias29.U2752.Signer.Scan.VisitData.OwnerLoop (Context)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000
attribute [local irreducible] SaltWire.index SaltWire.hide RingRows.price

variable {entry tree old decoded s t u v : MachineState} {q : Hash} {mark : Mark}
  {p : Place} {n b : Nat} {st : St} {d : Nat → Nat} {a : BitVec 256}

def Full (entry tree : MachineState) (mark : Mark) (old decoded : MachineState)
    (p : Place) (n b : Nat) (u : MachineState) :=
  Context entry tree mark old decoded p n b u ∧ ∃ d i, Saturated (Route.height p) u d i

def Post (entry tree : MachineState) (mark : Mark) (old decoded : MachineState)
    (p : Place) (n b : Nat) (q : Hash) (st : St) (a : BitVec 256) (u : MachineState) :=
  (Full entry tree mark old decoded p n b u ∧ Nonempty (Route.SaltRecords p a old decoded u)) ∨
  Route.OwnerRetry entry q mark (memory entry mark) n b st p u ∨
  ∃ s, Issued entry tree mark old decoded p n b (site p) q s u ∧
    Callback.status s (q (query s)) = 1 ∧ ¬ Callback.Veto s ∧
    Callback.Back (site p) u 1 ∧ Children s (regs s) u ∧
    Nonempty (Route.SaltRecords p a old decoded s) ∧ Nonempty (Route.SaltRecords p a old decoded u)

theorem Post.result (out : Post entry tree mark old decoded p n b q st a u) :
    Full entry tree mark old decoded p n b u ∨
    VisitData.OwnerLoop.End entry tree mark old decoded p n b (site p) q st u := by
  rcases out with ⟨full,_⟩|retry|⟨s,issued,yes,ok,back,children,_⟩
  · exact .inl full
  · exact .inr (.inl retry)
  · exact .inr (.inr ⟨s,issued,yes,ok,back,children⟩)

theorem Finish.post (out : Finish entry tree mark old decoded p n b q u)
    (live : Live entry q mark (inv entry q mark) (n+1) (b+1) st old)
    (path : Travel (Route.height p) q t u) (f : Route.SaltRecords p a old decoded t) :
    Piece image q (Post entry tree mark old decoded p n b q st a) u 0 := by
  have records := path.inputs.records f
  cases out with
  | full c node => exact ⟨0,.next (.inl ⟨⟨c,_,_,node⟩,⟨records⟩⟩)⟩
  | decline _ _ _ retry =>
    exact (retry.retry live).bind (c := 0) (fun _ next => ⟨0,.next (.inr (.inl next))⟩)
  | stop _ _ _ _ back =>
    exact Route.owner_stopped q (back.1.trans (tree_link _)) back.2
  | select _ call issued yes ok back children =>
    exact ⟨0,.next (.inr (.inr ⟨_,issued,yes,ok,back,children,path.before call f,⟨records⟩⟩))⟩

theorem loaded (r : Route.Search region old decoded p n b s t)
    (live : Live entry q mark (inv entry q mark) (n+1) (b+1) st old)
    (f : Route.SaltRecords p a old decoded t) :
    Piece image q (fun u => ∃ tree, Post entry tree mark old decoded p n b q st a u) t
      (allowance (Route.height p) + credits t) := by
  obtain ⟨tree,start⟩ := VisitData.data live
  obtain ⟨u,_,⟨ordinary,paid⟩,lim,path,out,_⟩ := bounded r start q f
  have walk : Piece image q (Eq u) t (allowance (Route.height p) + credits t) :=
    ⟨ordinary,paid.weaken (by omega) le_rfl⟩
  refine PaidSign.Piece.bind (c := 0) walk ?_
  rintro _ rfl
  exact (out.post live path f).bind (c := 0) (fun _ next => ⟨0,.next ⟨tree,next⟩⟩)

#print axioms Post.result
#print axioms Finish.post
#print axioms loaded
end Alias29.U2752.Signer.Scan.VisitData.FirstOffers
