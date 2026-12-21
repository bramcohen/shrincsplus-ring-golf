import Uniform2754ChainLateProofDpPrior
import Uniform2754ChainLateProofDpPrefixWords
import Uniform2754ChainLateProofDpDayCover
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n j : ℕ} (k : Fin 3) (p : Profile)
open CensusDp
set_option maxRecDepth 6000

variable (coarse : Bool) (rate : ℕ → ℕ → Bool → ℚ)
    (price : List ℕ → List ℕ → ℕ → Bool → ℚ) (V : ℕ → Hist → ℚ)
    (t : ℕ) (b : Node n j)

def quoteStep :=
  laneStep j t rate b.history (groups b t) (prior b 0 t) coarse price (V (t+1))
    b.cell.mask b.live

theorem quote_le (early : t < j) (hr : ∀ u d v, 0 ≤ rate u d v)
    (mono : ∀ u d, rate u d true ≤ rate u d false) (hp : ∀ l d u v, 0 ≤ price l d u v)
    (nn : ∀ u h, 0 ≤ V u h) (d : Sample n j)
    (m : d ∈ members k p (compatible k p coarse) t b) :
    quoteStep coarse rate price V t b ≤ stepOp n j t coarse rate price (V (t+1)) b.history := by
  obtain ⟨_,cell,ok⟩ := mem_filter.mp m
  obtain ⟨u,a,w,desc⟩ := ok early.le
  have h := schedule_step w.2.1 early.le coarse rate price (V (t+1)) hr mono hp (nn _)
  have e : ∀ v < t, b.cell.mask v =
      eligibility k (rerank k d.1 u.2) (rerankBucket k d.2.1 u) a v := by
    intro v hv
    rw [w.2.2.2,cell.2.2 v hv]
  unfold quoteStep
  rw [groups_eq k desc w.2.2.1 cell.2.1,prior_eq k desc w.2.2.1 cell.2.1,desc.1,desc.2.1]
  unfold laneStep
  simp_rw [prefix_evaluate e]
  exact h

theorem contract_of_quote (early : t < j) (hr : ∀ u d v, 0 ≤ rate u d v)
    (mono : ∀ u d, rate u d true ≤ rate u d false) (hp : ∀ l d u v, 0 ≤ price l d u v)
    (nn : ∀ u h, 0 ≤ V u h) (step : V t = stepOp n j t coarse rate price (V (t+1)))
    (part : ∀ d ∈ members k p (compatible k p coarse) t b,
      coversDay k p (compatible k p coarse) V t b (members k p (compatible k p coarse) t b)
        (boxMass b.cell.target b.cell.lane * quoteStep coarse rate price V t b)) :
    Contracts k p (compatible k p coarse) V t b := by
  by_cases empty : members k p (compatible k p coarse) t b = ∅
  · exact contracts_empty k p _ V t b nn empty
  obtain ⟨d,m⟩ := nonempty_iff_ne_empty.mpr empty
  apply contracts_of_cover
  refine Pays.mono (part d m) Subset.rfl ?_
  rw [capacity,if_pos early.le,step]
  exact mul_le_mul_of_nonneg_left (quote_le k p coarse rate price V t b early hr mono hp nn d m)
    (mul_nonneg (probNN _) (prod_nonneg fun _ _ => probNN _))

#print axioms contract_of_quote
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
