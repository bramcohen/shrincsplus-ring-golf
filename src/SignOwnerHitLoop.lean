import SignOwnerHitResult

/-! Iterate the actual first-pass offers. Each return to a suspended
root scan spends one offer credit, and walking to the next offer keeps
that counter unchanged. -/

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

theorem loop {s : MachineState} {d : Nat → Nat} (q : Hash)
    (c : Context entry tree mark old decoded p n b s)
    (atSite : Outcome (Route.height p) s d) :
    ∃ t, Travel (Route.height p) q s t ∧ Finish entry tree mark old decoded p n b q t := by
  rcases atSite with ⟨i,full⟩|hit
  · have same : Owner.Heap.Seek.Path (Route.height p) q s s :=
      .steps (.refl s) ⟨fun _ _ => rfl,rfl⟩
    exact ⟨s,same.travel,.full c full⟩
  obtain ⟨u,call,out|⟨next,resume,less⟩⟩ := dispatch c q hit
  · exact ⟨u,call.travel hit,out⟩
  obtain ⟨v,e,path,here⟩ := resume.run q
  have progress := lt_of_le_of_lt path.credits.le less
  obtain ⟨t,tail,done⟩ := loop q (afterWalk next path) here
  exact ⟨t,((call.travel hit).trans path.travel).trans tail,done⟩
termination_by credits s
decreasing_by exact progress

/-- No selected pair or intermediate callback state is supplied by the
caller. The endpoint includes the saturated frame or the actual callback
that ended the first pass. -/
theorem run (r : Route.Search region old decoded p n b s t)
    (start : Data entry tree old mark) (q : Hash) :
    ∃ u, Travel (Route.height p) q t u ∧ Finish entry tree mark old decoded p n b q u := by
  have c : Context entry tree mark old decoded p n b t :=
    ⟨r.toSaved,start.move r.extra,r.control⟩
  obtain ⟨v,d,_,_,_,path,out⟩ := Owner.Heap.Seek.run r.installed r.seek q
  obtain ⟨u,tail,done⟩ := loop q (afterWalk c path) (outcome out)
  exact ⟨u,path.travel.trans tail,done⟩

theorem bounded (r : Route.Search region old decoded p n b s t)
    (start : Data entry tree old mark) (q : Hash) (f : Route.SaltRecords p a old decoded t) :
    ∃ u k, MenuMiss.Path q t u k ∧
      k + (remaining (Route.height p) u + credits u) ≤ allowance (Route.height p) + credits t ∧
      Travel (Route.height p) q t u ∧ Finish entry tree mark old decoded p n b q u ∧
      Nonempty (Route.SaltRecords p a old decoded u) := by
  obtain ⟨u,path,out⟩ := run r start q
  obtain ⟨k,paid,lim⟩ := path.budget
  rw [installed r.installed] at lim
  exact ⟨u,k,paid,lim,path,out,⟨path.inputs.records f⟩⟩

#print axioms loop
#print axioms run
#print axioms bounded
end Alias29.U2752.Signer.Scan.VisitData.FirstOffers
