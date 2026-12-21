import Uniform2754ChainLateProofDpPaths
import Uniform2754ChainLateProofDpPaymentProduct
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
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

abbrev Sample (n j : ℕ) :=
  Σ _ : Ticket, Σ _ : Bucket n, Σ _ : Trace n j, ℕ → Finset (Fin n)

def samples (n j : ℕ) : Finset (Sample n j) :=
  univ.sigma fun x => univ.sigma fun y => univ.sigma fun z => maskSet k p x y z

def sampleFee (t : ℕ) (d : Sample n j) :=
  paymentAt k d.1 d.2.1 d.2.2.1 d.2.2.2 t

def atomMass (_ : Sample n j) : ℚ :=
  1 / Fintype.card (Bucket n) / Fintype.card Ticket

theorem sample_sum (hj : j < 44) :
    avg (fun x => avg (fun y : Bucket n => payments k p j x y)) =
      ∑ d ∈ samples k p n j, CensusDp.suffix (j+1) (sampleFee k) atomMass 0 d := by
  simp only [samples,sum_sigma,CensusDp.suffix,Nat.Ico_zero_eq_range,sampleFee,atomMass,
    ←mul_div_assoc,mul_one,avg,payments,trace_product k p _ _ _ hj,Finset.sum_div]

theorem atom_nn (d : Sample n j) : 0 ≤ atomMass d := by
  unfold atomMass
  positivity

theorem sample_nn (t : ℕ) (d : Sample n j) : 0 ≤ sampleFee k t d := by
  unfold sampleFee paymentAt dayWeight
  apply mul_nonneg
  · exact div_nonneg (daily_nonneg _ _ _ _ _)
      (prod_nonneg fun i _ => zero_le_one.trans (debit_one _ _ _ _ _ i))
  · unfold closeCost
    split
    · split
      · rw [blockCost,Alive.RankMask.price_eq]
        unfold avg
        exact div_nonneg (sum_nonneg fun _ _ => probNN _) (by positivity)
      · exact zero_le_one
    · exact zero_le_one

theorem mem_samples (d : Sample n j) : d ∈ samples k p n j ↔
    d.2.2.2 ∈ maskSet k p d.1 d.2.1 d.2.2.1 := by
  simp only [samples,mem_sigma,mem_univ,true_and]

-- Keep later membership goals from expanding the finite ticket spaces.
attribute [irreducible] samples

#print axioms sample_sum
#print axioms sample_nn
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
