import Uniform2754ChainLateProofDpRouteMass
import Uniform2754ChainLateProofDpRouteFee
import Uniform2754ChainLateProofDpActivation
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

theorem carry_none (s : TurnSlice n) (act : Action n) (d : Sample n j)
    (no : act.nextPair = none) :
    carryAt k (e.val+1) (child k e.val b (routed coarse e b s act) d) d = 1 := by
  simp [carryAt,child,routed,no,pairSet]

theorem carry_duo (s : TurnSlice n) (q : Bool → Fin n) (d : Sample n j)
    (ne : q false ≠ q true) :
    let debit := debitAt k d.1 d.2.1 d.2.2.1 (e.val+1)
    carryAt k (e.val+1) (child k e.val b (routed coarse e b s (.duo q)) d) d =
      debit (q s.turn) * debit (q (!s.turn)) := by
  have diff : q s.turn ≠ q (!s.turn) := by cases s.turn; exact ne; exact ne.symm
  rw [carryAt,if_pos (show e.val+1 ≤ j from e.isLt)]
  change (∏ i ∈ pairSet (some q), _) = _
  rw [ordered_set q s.turn,prod_insert (by simpa using diff),prod_singleton]

theorem route_bound (hj : j < 44) : routeBound k p coarse e b (pointRate (Event.width k)) := by
  intro s yes act d mem pick
  have facts := day_facts k p coarse e b s act d hj yes mem pick
  have acc := (mem_filter.mp mem).2
  have site := (yes.2 d (mem_filter.mp (mem_filter.mp mem).1).2.1 acc).1
  have nn (a : Action n) :
      0 ≤ boxMass (s.target e.val b) (routedLane k e b s a) :=
    mul_nonneg (probNN _) (prod_nonneg fun _ _ => probNN _)
  unfold actionBound allowance
  cases act with
  | idle =>
    rw [carry_none k coarse e b s .idle d rfl,Action.actionRate,mul_one,mul_one]
    exact mul_le_mul_of_nonneg_left (no_extra_fee k facts rfl) (nn .idle)
  | single i c h =>
    obtain ⟨pt,stable⟩ := single_point k p coarse e b s d hj mem pick
    have pos : 0 ≤ directMultiplier j e.val b.history c h := by
      unfold directMultiplier; split_ifs <;> norm_num
    have bound := direct_cost (nn (.single i c h)) (mul_nonneg yes.1 pos)
      (zero_lt_one.trans_le (debit_one _ _ _ _ _ _))
      (single_mass k e b s d c h (by omega) site pt stable) (single_fee k facts)
    rw [carry_none k coarse e b s (.single i c h) d rfl,mul_one,Action.actionRate]
    refine bound.trans_eq ?_
    unfold lanePrice
    ring
  | duo q =>
    obtain ⟨ne,pt⟩ := duo_point k p coarse e b s d hj mem pick
    have bound := ordered_cost (nn (.duo q)) yes.1
      (mul_pos (zero_lt_one.trans_le (debit_one _ _ _ _ _ _))
        (zero_lt_one.trans_le (debit_one _ _ _ _ _ _)))
      (duo_mass k e b s d ne site acc.2.1 pt) (no_extra_fee k facts rfl)
    rw [carry_duo k coarse e b s q d ne,Action.actionRate]
    refine bound.trans_eq ?_
    unfold lanePrice
    ring

#print axioms route_bound
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
