import Uniform2754ChainLateProofDpDayFacts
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

variable {e : Fin j} {b : Node n j} {s : TurnSlice n} {act : Action n} {d : Sample n j}

theorem no_extra_fee (f : DayFacts k e b s act d) (empty : act.newLanes = ∅) :
    dayWeight k d.1 d.2.1 d.2.2.1 e.val * carryAt k e.val b d ≤ s.factor := by
  have rest := f.rest
  rw [empty,empty_union] at rest
  rw [carryAt,if_pos e.isLt.le]
  cases pair : b.pair with
  | none =>
    rw [f.none pair]
    exact weight_empty e.castSucc f.center (by simpa [pair,pairSet] using rest) _
  | some q =>
    rw [f.paid q pair]
    exact weight_pair e.castSucc f.center q (oldTurn e d) (f.ne q pair)
      (by rw [rest,pair,ordered_set]) (f.fees q pair) _

theorem single_fee {i : Fin n} {c h : Bool} (f : DayFacts k e b s (.single i c h) d) :
    dayWeight k d.1 d.2.1 d.2.2.1 e.val * carryAt k e.val b d *
      debitAt k d.1 d.2.1 d.2.2.1 e.val i ≤
      s.factor * directMultiplier j e.val b.history c h := by
  have off := f.off i (mem_singleton_self i)
  have rest : (d.2.2.1 e.castSucc).2 = insert i (pairSet b.pair) := by
    rw [f.rest,Action.newLanes,singleton_union]
  rw [carryAt,if_pos e.isLt.le]
  refine (weight_add _ _ off).trans ?_
  have raw := f.single i c h rfl
  cases pair : b.pair with
  | none =>
    have eq : (d.2.2.1 e.castSucc).2 = {i} := by simpa [pair,pairSet] using rest
    refine (restart_one e.castSucc f.center eq).trans ?_
    rw [f.none pair,one_mul,f.rebate,Fin.coe_castSucc,raw,directMultiplier,f.pend,pair]
    unfold routeRebate
    split_ifs <;> simp_all
  | some q =>
    rw [pair,ordered_set q (oldTurn e d)] at off rest
    refine (daily_pair_one e.castSucc f.center q (oldTurn e d) (f.ne q pair)
      i off rest (f.fees q pair)).trans_eq ?_
    rw [f.paid q pair,Fin.coe_castSucc,raw,directMultiplier,f.pend,pair]
    simp [paidAt]

#print axioms no_extra_fee
#print axioms single_fee
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
