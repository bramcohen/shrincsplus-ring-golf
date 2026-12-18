import Uniform2754OrdinaryHistoryProbePickAdjDual
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Assignment
open Signed

variable {N : Type} [DecidableEq N] {S T : Finset N}

theorem dualUpper (sub : T ⊆ S) {w : N → ℚ} (low : ∀ j ∈ S,0 ≤ w j)
    (ordinary : ∀ j ∈ S,j ∉ T → w j ≤ 2) (paid : ∀ j ∈ T,w j ≤ 4)
    (f : ℕ → ℚ) (pos : ∀ i,0 ≤ f i) :
    (∑ x ∈ S.powerset,(∏ j ∈ x,w j)*f x.card) ≤ dualTag S.card T.card f := by
  rw [←flagged sub]
  apply sum_le_sum
  intro x hx
  apply mul_le_mul_of_nonneg_right _ (pos _)
  refine prod_le_prod (fun j hj => low j (mem_powerset.mp hx hj)) ?_
  intro j hj
  split
  · exact paid j ‹_›
  exact ordinary j (mem_powerset.mp hx hj) ‹_›

theorem dualExtension (sub : T ⊆ S) {k : ℕ} (small : T.card ≤ k) (fits : k ≤ S.card)
    {w : N → ℚ} (low : ∀ j ∈ S,0 ≤ w j)
    (ordinary : ∀ j ∈ S,j ∉ T → w j ≤ 2) (paid : ∀ j ∈ T,w j ≤ 4)
    (f : ℕ → ℚ) (pos : ∀ i,0 ≤ f i) :
    (∑ x ∈ S.powerset,(∏ j ∈ x,w j)*f x.card) ≤ dualTag S.card k f := by
  obtain ⟨U,tu,us,uk⟩ := exists_subsuperset_card_eq sub small fits
  rw [←uk]
  refine dualUpper us low (fun j sj hj => ordinary j sj (fun h => hj (tu h))) ?_ f pos
  intro j uj
  by_cases t : j ∈ T
  · exact paid j t
  exact (ordinary j (us uj) t).trans (by norm_num)

#print axioms dualExtension
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
