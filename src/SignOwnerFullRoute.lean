import SignOwnerFullGate
import SignOwnerHitRoute

/-! Use the full-handler decision at the live owner route. The clean
case retains the salt and the original owner inventory. A twin follows
the loaded return address to the paid retry. -/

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

def AtSecond (entry tree : MachineState) (mark : Mark) (old decoded : MachineState)
    (p : Place) (n b : Nat) (u : MachineState) :=
  Context entry tree mark old decoded p n b u ∧
  ∃ s d i, Gate (Route.height p) s u d i ∧ Second (Route.height p) u d

def ThroughFull (entry tree : MachineState) (mark : Mark) (old decoded : MachineState)
    (p : Place) (n b : Nat) (q : Hash) (st : St) (a : BitVec 256) (u : MachineState) :=
  (AtSecond entry tree mark old decoded p n b u ∧ Nonempty (Route.SaltRecords p a old decoded u)) ∨
  Route.OwnerRetry entry q mark (memory entry mark) n b st p u ∨
  ∃ s, Issued entry tree mark old decoded p n b (site p) q s u ∧
    Callback.status s (q (query s)) = 1 ∧ ¬ Callback.Veto s ∧
    Callback.Back (site p) u 1 ∧ Children s (regs s) u ∧
    Nonempty (Route.SaltRecords p a old decoded s) ∧ Nonempty (Route.SaltRecords p a old decoded u)

theorem ThroughFull.result (out : ThroughFull entry tree mark old decoded p n b q st a u) :
    AtSecond entry tree mark old decoded p n b u ∨
    VisitData.OwnerLoop.End entry tree mark old decoded p n b (site p) q st u := by
  rcases out with ⟨second,_⟩|retry|⟨s,issued,yes,ok,back,children,_⟩
  · exact .inl second
  · exact .inr (.inl retry)
  · exact .inr (.inr ⟨s,issued,yes,ok,back,children⟩)

theorem Post.through_full (out : Post entry tree mark old decoded p n b q st a s)
    (live : Live entry q mark (inv entry q mark) (n+1) (b+1) st old) :
    Piece image q (ThroughFull entry tree mark old decoded p n b q st a) s 0 := by
  rcases out with ⟨⟨ctx,d,i,sat⟩,⟨f⟩⟩|done
  · obtain ⟨t,gate⟩ := sat.dispatch ctx.control.ctrl ctx.control.link
    have path := gate.path q
    have run : Piece image q (Eq t) s 0 := ⟨_,.steps gate.steps (.next rfl)⟩
    refine PaidSign.Piece.bind (c := 0) run ?_
    rintro _ rfl
    rcases gate.choice with ⟨_,_,next⟩|⟨_,back,pc⟩
    · exact ⟨0,.next (.inl ⟨⟨afterWalk ctx path,_,_,_,gate,next⟩,⟨path.inputs.records f⟩⟩)⟩
    · have walk := path.walk (supported entry mark).bounds
      have retry := ctx.toSaved.owner_failed live (supported entry mark)
        (walk.frame.for_retry gate.base) (.back pc back.zero)
      exact retry.bind (c := 0) (fun _ x => ⟨0,.next (.inr (.inl x))⟩)
  · exact ⟨0,.next (.inr done)⟩

theorem loaded_through_full (r : Route.Search region old decoded p n b s t)
    (live : Live entry q mark (inv entry q mark) (n+1) (b+1) st old)
    (f : Route.SaltRecords p a old decoded t) :
    Piece image q (fun u => ∃ tree, ThroughFull entry tree mark old decoded p n b q st a u) t
      (allowance (Route.height p) + credits t) := by
  refine PaidSign.Piece.bind (c := 0) (loaded r live f) ?_
  rintro u ⟨tree,out⟩
  exact (out.through_full live).bind (c := 0) (fun _ next => ⟨0,.next ⟨tree,next⟩⟩)

#print axioms ThroughFull.result
#print axioms Post.through_full
#print axioms loaded_through_full
end Alias29.U2752.Signer.Scan.VisitData.FirstOffers
