import Uniform2754OrdinaryHistoryProbePickAdjTier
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

variable {N : Type} [DecidableEq N] {S T B : Finset N}

theorem gradedBound (sub : T ⊆ S) (marks : B ⊆ T) {k t : ℕ}
    (few : B.card ≤ k) (active : T.card ≤ t) (fits : k ≤ t) (full : t ≤ S.card)
    {w : N → ℚ} (low : ∀ j ∈ S,0 ≤ w j) (high : ∀ j ∈ S,w j ≤ 4)
    (ordinary : ∀ j ∈ S,j ∉ B → w j ≤ 2) (old : ∀ j ∈ S,j ∉ T → w j ≤ 1)
    (f : ℕ → ℚ) (pos : ∀ i,0 ≤ f i) :
    (∑ x ∈ S.powerset,(∏ j ∈ x,w j)*f x.card) ≤ tier S.card t k f := by
  obtain ⟨U,tu,us,ut⟩ := exists_subsuperset_card_eq sub active full
  obtain ⟨V,bv,vu,vk⟩ :=
    exists_subsuperset_card_eq (marks.trans tu) few (fits.trans_eq ut.symm)
  rw [←ut,←vk,←graded us vu]
  refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_right ?_ (pos x.card)
  refine prod_le_prod (fun j hj => low j (mem_powerset.mp hx hj)) ?_
  intro j hj
  have js := mem_powerset.mp hx hj
  split
  · exact high j js
  rename_i v
  split
  · exact ordinary j js (fun x => v (bv x))
  rename_i u
  exact old j js (fun x => u (tu x))

#print axioms gradedBound
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
