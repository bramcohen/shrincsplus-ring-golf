import SignLogCapPriced2752

/-! See docs/reduction/SignLogCapOrders2752.md. -/
namespace Uniform2752.GiveUp.LogRows.Orders
open ShrincsGolf RiscvZkvm.Rv64 OracleComp
open Alias29.Contest Alias29.Contest.SaltWire
open Alias29.Shortage (Ans)
open Alias29.SearchCost (lost)
open Alias29.U2752.OfferClass (packet)
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.SignRows (Stages)
open Uniform2752.CountScreen (data newCT)
open Uniform2752.CapRowBounds (Oold Ncap Lcap deltaCap enlargedShortCap CappedFirstPass)
open DirectRows (strictHit matchOffer)
open ShrincsGolfCandidate.Match (pr)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {D : Finset Query} {i : Fin 4} {p : Digest.Place} {b c : ℕ}
    {s : MachineState} {O Out : Type} {S : Salt → BitVec 256 → Stages O Out}
    {visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)}
    {h : Header D i p b c} {n : ℕ} {x : RetryPrefix.Env D (2^25)}
    {a : BitVec 256} {u : D → Ans}

theorem Root.minimum (r : Root) (i : Fin 4) (g : r.Good i) :
    Oold i.val ≤ (r.order i).length :=
  (r.size i g).ge.trans (List.take_sublist _ _).length_le

theorem cap_eq (i : Fin 4) : Ncap i.val = offers i.val := by
  fin_cases i <;> rfl

structure CapEvents {Z : Type} [Fintype Z] (i : Fin 4) (root : Z → Root) (ovf : Z → Prop) :
    Prop where
  old : pr (fun z => ¬ (root z).Good i) ≤ (Lcap i.val : ℝ)
  bucket : pr (fun z => (root z).Good i ∧ ovf z) ≤ (deltaCap i.val : ℝ)
  extra : pr (fun z => (root z).Good i ∧ ¬ ovf z ∧
    ((root z).order i).length < Ncap i.val) ≤ (enlargedShortCap i.val : ℝ)

def CapLocal (h : Header D i p b c) (s : MachineState) (n : ℕ)
    (u : D → Ans) (tape : Fin (2^25) → Ans) (F : Stages O Out) (t : Hash) : Prop :=
  let Z := (drawSplit h.draw).N → Ans
  ∃ (carry : Z → Fin (newCT i.val)) (root : Z → Root) (ovf : Z → Prop),
    CapEvents i root ovf ∧
    ∀ v : R D i.val p → Ans,
      let z := ((drawSplit h.draw).equiv v).1
      (root z).Good i → ¬ ovf z → localFailure i p F (oracleAt s n u tape v) t →
      lost (strictHit (carry z)) (matchOffer (carry z))
        (fun j => oracleAt s n u tape v (packet i.val b c (payload j)))
        ((root z).order i) 14 = true

def CapReached (h : Header D i p b c) (s : MachineState)
    (S : Salt → BitVec 256 → Stages O Out) (n : ℕ) (x : RetryPrefix.Env D (2^25))
    (a : BitVec 256) (u : D → Ans) : Prop :=
  let tape := Function.update x.2 (Refresh.pos (2^25) n) a
  let F := fixedStages s S n u a
  let t := oracleAt (i := i) (p := p) s n u tape (fun _ => 0)
  Reached i p F t → CapLocal h s n u tape F t

theorem CapReached.priced (work : CapReached h s S n x a u)
    (r : Phys.ReplayFacts s visit S (C s D) (R D)) :
    CapPriced h s n u (Function.update x.2 (Refresh.pos (2^25) n) a) (failed s S n x a p i) := by
  let tape := Function.update x.2 (Refresh.pos (2^25) n) a
  let ref : R D i.val p → Ans := fun _ => 0
  by_cases act : Reached i p (fixedStages s S n u a) (oracleAt s n u tape ref)
  · obtain ⟨carry,root,ovf,events,sim⟩ := work act
    refine ⟨carry,fun z => ¬ (root z).Good i,ovf,
      fun z => ((root z).order i).length < Ncap i.val,fun z => (root z).order i,
      fun z g _ => (root z).unique i (of_not_not g),events.old,?_,?_,
      fun z g _ => (root z).minimum i (of_not_not g),fun _ _ _ e => le_of_not_gt e,?_⟩
    · simpa only [not_not] using events.bucket
    · simpa only [not_not] using events.extra
    · refine fun v good ok bad => ?_
      exact sim v (of_not_not good) ok (failed_local r n x a u v ref bad).2
  · exact cap_vacuous fun v bad => act (failed_local r n x a u v ref bad).1

def CapReached.pass (work : CapReached h s S n x a u)
    (r : Phys.ReplayFacts s visit S (C s D) (R D)) :
    CappedFirstPass i.val (R D i.val p) (fun v =>
      Phys.LogCapPrefix.failedAt s S n x a p i
        ((Phys.LogCapPrefix.placeSub (R D i.val p)).install u v)) :=
  (work.priced r).pass

end
end Uniform2752.GiveUp.LogRows.Orders
