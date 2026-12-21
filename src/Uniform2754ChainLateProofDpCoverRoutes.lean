import Uniform2754ChainLateProofDpFundAction
import Uniform2754ChainLateProofDpPaySlices
import Uniform2754ChainLateProofDpQuote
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
    (rate : ℕ → ℕ → Bool → ℚ)

def routeRebate := rebated j (CensusDp.base j) e.val b.history.flags

def routeBound :=
  ∀ s : TurnSlice n, coherent e.val b s k (routeRebate e b) →
    ∀ act d, d ∈ sliceMembers k p coarse e b s → takesAt k p coarse e b act d →
      actionBound k coarse e b s rate act d

theorem cover_routes (price : List ℕ → List ℕ → ℕ → Bool → ℚ)
    (hp : ∀ l d t last, 0 ≤ price l d t last)
    (prices : ∀ A : ℕ → Finset (Fin n), (∀ u > j, A u = ∅) → Prices j A price)
    (hj : j < 44) (V : ℕ → Hist → ℚ) (nn : ∀ t h, 0 ≤ V t h)
    (hr : ∀ u d v, 0 ≤ rate u d v) (pay : routeBound k p coarse e b rate)
    (d : Sample n j) (mem : d ∈ members k p (compatible k p coarse) e.val b) :
    coversDay k p (compatible k p coarse) V e.val b (members k p (compatible k p coarse) e.val b)
      (boxMass b.cell.target b.cell.lane * quoteStep coarse rate price V e.val b) := by
  obtain ⟨u,a,w,desc⟩ := (mem_filter.mp mem).2.2 e.isLt.le
  have later (h : b.pair ≠ none) : 0 < e.val := by
    obtain ⟨q,pair⟩ := Option.ne_none_iff_exists'.mp h
    obtain ⟨l,eq,_⟩ := (desc.2.2.1 q).mp pair
    omega
  let v := fun (S : Finset (Fin n)) (m : ℕ) =>
    laneChoices j e.val rate b.history S.card m
      (evaluateSet j e.val coarse price (V (e.val+1)) b.history b.cell.mask b.live S)
      (groups b e.val) (prior b 0 e.val)
  unfold coversDay
  refine pay_slices _ _ _ _ _ _ (by omega : e.val < 46) (shape_of_plan k w.2.1 desc)
    (routeRebate e b) later v ?_
  intro s yes
  rw [←mul_assoc]
  refine fund_route j e.val rate b.history s.survivors.card s.mode (sliceEval coarse e b s price V)
    (prior b (lowerDate j e.val) e.val) (prior b 0 e.val) s.turn _ _ (sliceMembers k p coarse e b s)
    _ (activeSet b) (takesAt k p coarse e b) ?_ ?_
  · exact fun act => fund_action k p coarse e b s rate act price hp prices hj yes V nn hr (pay s yes act)
  · intro z mz
    exact slice_offer k p coarse e b hj yes z (mem_filter.mp mz).1 (mem_filter.mp mz).2

#print axioms cover_routes
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
