import Uniform2754ChainLateProofDpNode
import Uniform2754ChainLateProofDpPaymentCover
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

variable (ok : ℕ → Node n j → Sample n j → Prop)
    (V : ℕ → Hist → ℚ) (t : ℕ) (b : Node n j)

def advances (d : Sample n j) (c : Node n j × ℚ) :=
  0 ≤ c.2 ∧ d ∈ members k p ok (t+1) c.1 ∧
    sampleFee k t d * carryAt k t b d ≤ c.2 * carryAt k (t+1) c.1 d

def bill (c : Node n j × ℚ) := c.2 * capacity V (t+1) c.1

def coversDay (U : Finset (Sample n j)) (v : ℚ) :=
  Pays (advances k p ok t b) (bill V t) U v

theorem contracts_of_cover
    (h : coversDay k p ok V t b (members k p ok t b) (capacity V t b)) :
    Contracts k p ok V t b := by
  obtain ⟨B,nn,hit,sum⟩ := h
  refine ⟨B.filter (fun c => 0 ≤ c.2),fun _ m => (mem_filter.mp m).2,?_,?_⟩
  · intro d hd
    obtain ⟨c,m,positive,rest⟩ := hit d hd
    exact ⟨c,mem_filter.mpr ⟨m,positive⟩,rest⟩
  · exact le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun c m _ => nn c m)) sum

theorem capacity_nn (nn : ∀ t h, 0 ≤ V t h) : 0 ≤ capacity V t b := by
  apply mul_nonneg (mul_nonneg (probNN _) (prod_nonneg fun _ _ => probNN _))
  split
  · exact nn _ _
  · exact zero_le_one

theorem contracts_empty (nn : ∀ t h, 0 ≤ V t h) (empty : members k p ok t b = ∅) :
    Contracts k p ok V t b := by
  apply contracts_of_cover
  rw [empty]
  exact Pays.empty (capacity_nn V t b nn)

#print axioms contracts_of_cover
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
