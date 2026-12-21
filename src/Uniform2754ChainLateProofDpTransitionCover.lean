import Uniform2754ChainLateProofDpWeightedCover
import Uniform2754ChainLateProofDpStable
import Uniform2754ChainLateProofDpWeight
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

theorem transition_cover (early : t < j) (nn : ∀ t h, 0 ≤ V t h)
    (U : Finset (Sample n j)) (g : Transition n)
    (X : Ticket → Prop) (Y : Fin n → Ticket → Prop)
    (target : stableAt k (t+1) X) (lanes : ∀ i, stableAt k (t+1) (Y i))
    (fixed : ∀ i ∉ revealed b g, Y i = b.cell.lane i)
    (insideXY : ∀ d ∈ U, inside X Y d.1 d.2.1)
    (hit : ∀ d ∈ U, d ∈ members k p ok (t+1) (child k t b g d))
    (allowance value : ℚ) (pos : 0 ≤ allowance * value)
    (eval : ∀ d ∈ U, closeCost j d.2.2.2 t * V (t+1) g.history = value)
    (pay : ∀ d ∈ U, boxMass X Y * (dayWeight k d.1 d.2.1 d.2.2.1 t * carryAt k t b d) ≤
      allowance * carryAt k (t+1) (child k t b g d) d) :
    coversDay k p ok V t b U (allowance * value) := by
  let c := child k t b g
  let fee := fun d => sampleFee k t d * carryAt k t b d / carryAt k (t+1) (c d) d
  have cp (d) : 0 < carryAt k (t+1) (c d) d := zero_lt_one.trans_le (carry_one _ _ _ _)
  refine weighted_cover k p ok V t b early nn U X Y _ pos c fee ?_
    (fun d m => child_sub k t b g d X Y target lanes fixed (insideXY d m))
    (fun d _ e _ => child_overlap k t b g d e) ?_
  · intro d m
    refine ⟨div_nonneg (mul_nonneg (sample_nn k t d) (zero_le_one.trans (carry_one _ _ _ _)))
      (cp d).le,hit d m,?_⟩
    exact le_of_eq (div_mul_cancel₀ _ (cp d).ne').symm
  · intro d m
    have nv : 0 ≤ value := by rw [←eval d m]; exact mul_nonneg (close_nn _ _ _) (nn _ _)
    have le := (div_le_iff₀ (cp d)).mpr (pay d m)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right le nv)
    rw [←eval d m]
    change boxMass X Y * (fee d * V (t+1) g.history) = _
    unfold fee sampleFee paymentAt
    ring

#print axioms transition_cover
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
