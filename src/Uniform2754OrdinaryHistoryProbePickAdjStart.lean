import Uniform2754OrdinaryHistoryProbePickAdjRate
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

theorem startGroup (hu : Width u) (h : regularSend g)
    (un : Paired.History2754Arrival.unique g) (dom : Paired.History2754Arrival.domain b g)
    (S : Finset H) (w : ℕ) (release : ∀ j ∈ S,∃ t r m,g j = .released w t r m)
    (i j : H → ℕ) (low : ∀ x ∈ S,28 ≤ i x) (hi : ∀ x ∈ S,i x < 36)
    (depth : ∀ x ∈ S,j x ≤ 8) (d : ℕ) :
    (∑ a ∈ powersetCard d S,∏ x ∈ a,2048 * startCost u b (i x) (j x) (g x)) ≤ agePrice S.card d := by
  let T := S.filter (tagged g w 2)
  have one : T.card ≤ 1 := card_le_one.mpr fun _ hx _ hy =>
    un w 2 (Or.inl rfl) _ _ (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have price (x : H) (hx : x ∈ S) :
      2048 * startCost u b (i x) (j x) (g x) ≤ if x ∈ T then 4 else 2 := by
    have e := startAge (b:=b) hu (low x hx) (hi x hx) (depth x hx) (g x)
    obtain ⟨t,r,m,p⟩ := release x hx
    have a := dom x
    rw [p] at a e ⊢
    have direct (mtrue : m=true) : r≠4 := by
      subst m
      have := h x w t r p
      omega
    have cap := e.trans (releaseBound a.2.2.1 direct)
    split_ifs at cap ⊢ <;> try linarith
    rename_i missing tag
    exact (missing (mem_filter.mpr ⟨hx,t,by rw [p,tag.1,tag.2]⟩)).elim
  refine onePremium (filter_subset _ _) one d ?_ ?_ ?_
  · intro x _
    apply mul_nonneg (by norm_num)
    cases g x <;> simp only [startCost,startPin,siteRate] <;> (try split) <;> positivity
  · intro x hx hx'
    exact (price x hx).trans_eq (if_neg hx')
  intro x hx
  exact (price x (mem_filter.mp hx).1).trans_eq (if_pos hx)

#print axioms startGroup
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
