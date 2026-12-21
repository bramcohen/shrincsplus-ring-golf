import Uniform2754ChainLateProofDpCoverRoutes
import Uniform2754ChainLateProofDpWeightAdd
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n j : ℕ} (k : Fin 3) {x : Ticket} {y : Bucket n}
variable {a : Schedule n j} {r : Fin n → ℕ}
open CensusDp

variable (p : Profile) (coarse : Bool) (e : Fin j) (b : Node n j)

variable (s : TurnSlice n) (act : Action n) (d : Sample n j)

def oldTurn := Event.turn d.1 (e.val-1)

def paidAt (q : Bool → Fin n) :=
  let a := oldTurn e d
  (paidPair a (rebateAt k d.1 d.2.1 d.2.2.1 e.castSucc) (Event.turn d.1 e.val)
    (Event.turn (d.2.1 (q a)) e.val) (Event.turn (d.2.1 (q (!a))) e.val) : ℚ)

structure DayFacts : Prop where
  center : ∀ i ∈ (d.2.2.1 e.castSucc).1, together k d.1 (d.2.1 i) e.val
  rest : (d.2.2.1 e.castSucc).2 = act.newLanes ∪ pairSet b.pair
  off : ∀ i ∈ act.newLanes, i ∉ pairSet b.pair
  pend : b.history.pending = b.pair.isSome
  rebate : rebateAt k d.1 d.2.1 d.2.2.1 e.castSucc = routeRebate e b
  none : b.pair = Option.none → s.factor = 1
  paid : ∀ q, b.pair = some q → s.factor = paidAt k e d q
  ne : ∀ q, b.pair = some q → q (oldTurn e d) ≠ q (!(oldTurn e d))
  fees : ∀ q, b.pair = some q → ∀ v,
    rawFactor k d.1 (d.2.1 (q v)) j (e.val+1) =
      (releaseFee (pairGap (oldTurn e d) (oldTurn e d) v (Event.turn d.1 e.val)
        (Event.turn (d.2.1 (q v)) e.val)).natAbs : ℚ)
  single : ∀ i c h, act = .single i c h →
    rawFactor k d.1 (d.2.1 i) j (e.val+1) = (if c || h then 1 else 2)

theorem day_facts (hj : j < 44) (yes : coherent e.val b s k (routeRebate e b))
    (mem : d ∈ sliceMembers k p coarse e b s) (pick : takesAt k p coarse e b act d) :
    DayFacts k e b s act d := by
  obtain ⟨u,a,w,desc,route⟩ := pick
  obtain ⟨m,acc⟩ := mem_filter.mp mem
  have mode := (yes.2 d (mem_filter.mp m).2.1 acc).2
  have shape := shape_of_plan k w.2.1 desc
  have flags : b.history.flags = flagsAt k d.1 d.2.1 d.2.2.1 e.val := by
    rw [desc.1]
    change flagsAt k (rerank k d.1 u.2) (rerankBucket k d.2.1 u) (encode k _ _ a) e.val = _
    rw [w.2.2.1,flagsAt,funext (day_swap (k:=k) (x:=d.1) (y:=d.2.1) (z:=d.2.2.1) hj u)]
    rfl
  have rebate : rebateAt k d.1 d.2.1 d.2.2.1 e.castSucc = routeRebate e b := by
    rw [routeRebate,flags]; rfl
  refine ⟨?_,?_,?_,shape.pend,rebate,?_,?_,?_,?_,?_⟩
  · intro i hi
    rw [←w.2.2.1] at hi
    have same := (mem_filter.mp hi).2.2
    unfold together at same ⊢
    simpa only [Fin.coe_castSucc,rerankBucket,swapSite _ _ _ e.val (by omega)] using same
  · rw [←w.2.2.1,pair_set_eq desc.2.2.1]
    exact takes_restart w.2.1 route
  · intro i hi
    rw [←takes_fresh route] at hi
    rw [pair_set_eq desc.2.2.1]
    exact (mem_sdiff.mp hi).2
  · intro h
    rcases mode with m | ⟨q,pair,_⟩
    · exact m.2.2.2
    · simp [h] at pair
  · intro q pair
    rcases mode with m | ⟨l,eq,_,_,f⟩
    · simp [m.1] at pair
    · have same := Option.some.inj (eq.symm.trans pair)
      subst l
      rw [paidAt,rebate,acc.2.1]
      exact f
  · intro q pair
    have ne := (shape.pair q pair).1
    cases oldTurn e d; exact ne; exact ne.symm
  · intro q pair v
    obtain ⟨l,eq,hit⟩ := (desc.2.2.1 q).mp pair
    have f := pair_fees (x:=d.1) (y:=d.2.1) hj u a w.2.1 l q hit v
    rw [show l.val+2 = e.val+1 by omega,eq,show l.val = e.val-1 by omega] at f
    exact f
  · intro i c h eq
    subst act
    have obs := w.2.1.1 e
    rw [route.2.1,positiveAt] at obs
    rw [←swapFactor k d.1 (d.2.1 i) u.2 (fun l => u.1 l i) _ hj (by omega)]
    exact (direct_result j obs.1 c route.2.2).2

#print axioms day_facts
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
