import Uniform2754OrdinaryHistoryProbeSignedTransform
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

variable {T : Type} [Fintype T]
theorem mixSum (L : List (ℚ × ℚ)) (m : T → ℚ) (f : T → ℕ → ℚ) (i : ℕ) :
    (∑ t,m t * Signed.mix L (f t) i) =
    Signed.mix L (fun j => ∑ t,m t * f t j) i := by
  induction L generalizing i with
  | nil => rfl
  | cons a L ih =>
    simp only [Signed.mix,mul_add,sum_add_distrib]
    rw [←ih,←ih,mul_sum,mul_sum]
    congr 1 <;> apply sum_congr rfl <;> intro t _ <;> ring

theorem avgDiff (L : List (ℚ × ℚ)) (m : T → ℚ) (f : T → ℕ → ℚ) :
    (∑ t,m t * Signed.mix L (diff (f t)) 0) =
    Signed.mix L (diff (fun j => ∑ t,m t * f t j)) 0 := by
  rw [mixSum L m (fun t => diff (f t))]
  congr 1
  funext i
  exact mixSum (List.replicate i (-2036,2048)) m f 0

theorem averagePrice (L : List (ℚ × ℚ)) (low : ∀ a ∈ L,0 ≤ a.1 ∧ 0 ≤ a.2)
    (m : T → ℚ) (pos : ∀ t,0 ≤ m t)
    (cost : T → ℚ) (f : T → ℕ → ℚ)
    (row : ∀ t,cost t ≤ Signed.mix L (diff (f t)) 0)
    (upper : ℕ → ℚ)
    (cap : ∀ j, j ≤ L.length → diff (fun i => ∑ t,m t*f t i) j ≤ upper j) :
    (∑ t,m t * cost t) ≤ Signed.mix L upper 0 := by
  refine le_trans (sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (row t) (pos t)) ?_
  rw [avgDiff]
  exact Signed.mixLe L low _ (fun j _ h => cap j (by simpa using h))

#print axioms averagePrice
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
