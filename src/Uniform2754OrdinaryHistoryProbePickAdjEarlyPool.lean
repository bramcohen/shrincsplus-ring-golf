import Uniform2754OrdinaryHistoryProbePickAdjEarlyPoint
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

open Paired Paired.History2754Arrival
variable {H : Type} [DecidableEq H] {u b : ℕ} {g : H → Status}


open Reentry.Partial Reentry.Partial.Flex
open Reentry.Partial.Flex.Wide.History2754.Witness.Repeated


theorem pricedPool (hu : Width u) (h : regularSend g)
    (dom : Paired.History2754Arrival.domain b g) (un : Paired.History2754Arrival.unique g)
    (S : Finset H) (pool : ∀ x ∈ S,earlyPool g x)
    (i j : H → ℕ) (w t : ℕ) (low : ∀ x ∈ S,28 ≤ i x) (hi : ∀ x ∈ S,i x < 36)
    (depth : ∀ x ∈ S,j x ≤ 8) (whenOld : ∀ x ∈ S,4*w + 11 ≤ i x+1)
    (active : (S.filter (recentAt w g)).card ≤ t) (full : t ≤ S.card)
    (f : ℕ → ℚ) (pos : ∀ i,0 ≤ f i) :
    (∑ x ∈ S.powerset,(∏ y ∈ x,2048 * startCost u b (i y) (j y) (g y))*f x.card) ≤
      tier S.card t (min t (6-w)) f := by
  let B := S.filter (extraAt w g)
  let T := S.filter (recentAt w g)
  have marks : B ⊆ T := by
    intro x hx
    obtain ⟨sx,a,wa,k,e⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨sx,a,k,2,true,e,wa⟩
  have few : B.card ≤ min t (6-w) :=
    le_min ((card_le_card marks).trans active) (tagCount un w S pool)
  have unit (x : H) (hx : x ∈ S) :=
    earlyPoint hu h dom x (pool x hx) (i x) (j x) w (low x hx) (hi x hx)
      (depth x hx) (whenOld x hx)
  refine gradedBound (filter_subset _ _) marks few active (min_le_left _ _) full ?_ ?_ ?_ ?_ f pos
  · intro x _
    apply mul_nonneg (by norm_num)
    cases g x <;> simp only [startCost,startPin,siteRate] <;> (try split) <;> positivity
  · intro x hx
    exact (unit x hx).trans (by split_ifs <;> norm_num)
  · intro x hx nx
    have no : ¬ extraAt w g x := fun p => nx (mem_filter.mpr ⟨hx,p⟩)
    exact (unit x hx).trans (by rw [if_neg no];split <;> norm_num)
  intro x hx nx
  have no : ¬ extraAt w g x := fun p => nx (marks (mem_filter.mpr ⟨hx,p⟩))
  have old : ¬ recentAt w g x := fun p => nx (mem_filter.mpr ⟨hx,p⟩)
  exact (unit x hx).trans_eq (by rw [if_neg no,if_neg old])

#print axioms pricedPool
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
