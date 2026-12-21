import Uniform2754ChainLateProofDpRoutedBox
import Uniform2754ChainLateProofDpRoutedMember
import Uniform2754ChainLateProofDpTransitionCover
import Uniform2754ChainLateProofDpChargeNN
import Uniform2754ChainLateProofDpFundRoute
import Uniform2754ChainLateProofDpBlockPrice
import Uniform2754ChainLateProofDpTerminalInj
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

variable (p : Profile) (coarse : Bool) (e : Fin j) (b : Node n j) (s : TurnSlice n)
    (rate : ℕ → ℕ → Bool → ℚ) (act : Action n)

def sliceMembers :=
  (members k p (compatible k p coarse) e.val b).filter (fun d => s.accepts e.val b d)

def allowance :=
  s.mass e.val b * s.factor *
    act.actionRate j e.val rate b.history (prior b (lowerDate j e.val) e.val)
      (prior b 0 e.val) s.turn

def actionBound (d : Sample n j) :=
  boxMass (s.target e.val b) (routedLane k e b s act) *
      (dayWeight k d.1 d.2.1 d.2.2.1 e.val * carryAt k e.val b d) ≤
    allowance e b s rate act *
      carryAt k (e.val+1) (child k e.val b (routed coarse e b s act) d) d

def sliceEval (price : List ℕ → List ℕ → ℕ → Bool → ℚ) (V : ℕ → Hist → ℚ) :=
  evaluateSet j e.val coarse price (V (e.val+1)) b.history b.cell.mask b.live s.survivors

theorem fund_action (price : List ℕ → List ℕ → ℕ → Bool → ℚ)
    (hp : ∀ l d t last, 0 ≤ price l d t last)
    (prices : ∀ A : ℕ → Finset (Fin n), (∀ u > j, A u = ∅) → Prices j A price)
    (hj : j < 44) {rebate : Bool} (yes : coherent e.val b s k rebate)
    (V : ℕ → Hist → ℚ) (nn : ∀ t h, 0 ≤ V t h) (hr : ∀ u d v, 0 ≤ rate u d v)
    (pay : ∀ d ∈ sliceMembers k p coarse e b s, takesAt k p coarse e b act d →
      actionBound k coarse e b s rate act d) :
    Funds (advances k p (compatible k p coarse) e.val b) (bill V e.val)
      (sliceMembers k p coarse e b s) (s.mass e.val b * s.factor)
      (takesAt k p coarse e b act)
      (act.charge j e.val rate b.history s.survivors.card s.mode (sliceEval coarse e b s price V)
        (prior b (lowerDate j e.val) e.val) (prior b 0 e.val) s.turn) := by
  let U := (sliceMembers k p coarse e b s).filter (takesAt k p coarse e b act)
  let g := routed coarse e b s act
  let v := sliceEval coarse e b s price V (routedOutput e b s act)
  have pos : 0 ≤ allowance e b s rate act * v := by
    refine mul_nonneg (mul_nonneg (mul_nonneg ?_ yes.1) (act.rate_nn _ _ _ _ _ _ _ hr)) ?_
    · exact mul_nonneg (probNN _) (prod_nonneg fun _ _ => probNN _)
    · unfold v sliceEval evaluateSet
      dsimp only
      split
      · exact mul_nonneg (hp _ _ _ _) (nn _ _)
      · exact nn _ _
  unfold Funds Action.charge
  rw [←mul_assoc]
  change coversDay k p (compatible k p coarse) V e.val b U (allowance e b s rate act * v)
  by_cases empty : U = ∅
  · rw [empty]; exact Pays.empty pos
  have boxes (d) (m : d ∈ U) :=
    routed_inside k coarse e b s act p hj yes d
      (mem_filter.mp (mem_filter.mp (mem_filter.mp m).1).1).2.1
      (mem_filter.mp (mem_filter.mp m).1).2 (mem_filter.mp m).2
  obtain ⟨d,md⟩ := nonempty_iff_ne_empty.mpr empty
  have move (d) (m : d ∈ U) :=
    routed_member k p coarse e b s act hj yes d (mem_filter.mp (mem_filter.mp m).1).1
      (mem_filter.mp (mem_filter.mp m).1).2 (mem_filter.mp m).2 price
      (prices _ (paid_off k p (mem_filter.mp (mem_filter.mp (mem_filter.mp m).1).1).1))
      (V (e.val+1))
  exact transition_cover k p _ V e.val b e.isLt nn U g _ _ (boxes d md).1 (boxes d md).2.1
    (routed_fixed k coarse e b s act) (fun d m => (boxes d m).2.2) (fun d m => (move d m).1)
    _ _ pos (fun d m => (move d m).2.symm)
    (fun d m => pay d (mem_filter.mp m).1 (mem_filter.mp m).2)

#print axioms fund_action
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
