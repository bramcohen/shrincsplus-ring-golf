import Uniform2754IncompletePrefixCoeff
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
namespace Forest

theorem extract (w : Spot → ℚ) (s : Finset Spot) (r : ℕ)
    (nn : ∀ z, 0 ≤ w z) {x : ℚ} (hx : 0 ≤ x) :
    x^r * coeff w s r ≤ ∏ z ∈ s, (1+x*w z) := by
  rw [coeff,mul_sum,prod_one_add]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun u : Finset Spot => u.card = r) s.powerset)
    (fun u _ _ => prod_nonneg fun z _ => mul_nonneg hx (nn z)))
  apply sum_le_sum
  intro u hu
  rw [prod_mul_distrib,prod_const,(mem_filter.mp hu).2]

theorem extractMarks (R : Roots) (s : Finset Spot) (r : ℕ) {x : ℚ} (hx : 0 ≤ x) :
    x^r * spotMarks R s r ≤ ∏ z ∈ s, (1+x*labelPrice R r z.1) := by
  rw [coeffMarks]
  exact extract _ _ _ (fun _ => by unfold labelPrice; positivity) hx

#print axioms extractMarks
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
