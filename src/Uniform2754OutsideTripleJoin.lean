import Uniform2754OutsideTripleAgeWord
import Uniform2754OutsideTripleHistoricalCoupling
import Uniform2754OutsideTripleHistoricalSwap
import Uniform2754OutsideTripleHistoricalWindows
import Uniform2754OutsideTripleMajorSpread
import Uniform2754OutsideTripleSparseTwo
import Uniform2754OutsideTripleTensorPool
import Uniform2754OutsideTripleTensorPrice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

theorem ceilings :
    totalOrdered * 10^6 ≤ 316236874780696994351416426422 ∧
    totalResidual * 10^6 ≤ 256046 * 10^29 :=
  ⟨Tensor.checked,residualGuardNumeric⟩

def openCost := ∑ j, ∑ k, ∑ i, Tensor.unpaid j k i

theorem pooledCeiling :
    (totalOrdered + totalResidual) * 10^6 - rebate ≤ openCost + 2684/10^10 := by
  have h := Tensor.pooled
  rw [actualSplit] at h
  unfold openCost rebate
  linarith only [h]

theorem fromOpenCost
    (h : (∑ i : Fin 26,retainedAt i) + openCost + 2684/10^10 ≤ 467218678/10^5) :
    smallBill deepRate ≤ (467218678/10^5)/10^6 := by
  rw [pooledRoutes,←refund_eq,←routeTotals.1,←routeTotals.2]
  linarith only [pooledCeiling,h]

namespace Age
/-- Abstract price of a fixed request schedule. Physical row budgets and
the covering expansion of accepted trajectories remain separate hypotheses. -/
theorem byWords {q : ℕ} (hq : 3 ≤ q)
    (d r : Fin 11 × Fin 4 → ℕ) (s t : Equiv.Perm (Fin 11 × Fin 4))
    (w : ∀ i, Fin (d i) → Fin q → ℚ)
    (S : ∀ i, Finset (Fin (d i) → Fin q))
    (pos : ∀ i a h, 0 ≤ w i a h)
    (rows : ∀ i a, (∑ h,w i a h) ≤ (q:ℚ)+3*r (s i)+r (t i)) :
    (∏ i, ∑ f ∈ S i, ∏ a,w i a (f a)) ≤
      ∏ b : Fin 11,word q (∑ j,d (b,j)) (∑ j,r (b,j)) := by
  apply (schedule (by omega : 0 < q) d r s t w S pos rows).trans
  change (∏ i,word q (d i) (r i)) ≤ _
  rw [Fintype.prod_prod_type]
  apply prod_le_prod
  · intro i _
    apply prod_nonneg
    intro j _
    unfold word requests sendRelease anyRelease
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (mul_nonneg (Fpos ..).le (Fpos ..).le)) (Gpos ..).le) (Gpos ..).le
  intro b _
  exact collectWord univ hq (fun j => d (b,j)) (fun j => r (b,j))
end Age

#print axioms ceilings
#print axioms fromOpenCost
#print axioms Age.byWords
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
