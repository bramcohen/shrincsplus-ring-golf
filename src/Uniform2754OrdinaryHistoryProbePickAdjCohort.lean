import Uniform2754OrdinaryHistoryProbePickAdjPlain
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


theorem cohort (hu : Width u) (h : regularSend g) (un : Paired.History2754Arrival.unique g)
    (S : Finset H) (w : ℕ) (release : ∀ j ∈ S,∃ t r m,g j = .released w t r m)
    (i : H → ℕ) (d : ℕ) :
    (∑ x ∈ powersetCard d S,∏ j ∈ x,4096 * (g j).rate u b (i j)) ≤ agePrice S.card d := by
  let T := S.filter (tagged g w 2)
  have one : T.card ≤ 1 := card_le_one.mpr fun _ hx _ hy =>
    un w 2 (Or.inl rfl) _ _ (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have off (j : H) (hj : j ∈ S) : (g j).live=false := by
    obtain ⟨t,r,m,e⟩ := release j hj
    rw [e];rfl
  refine onePremium (filter_subset _ _) one d
    (fun j _ => mul_nonneg (by norm_num) (Status.ratePos ..)) ?_ ?_
  · intro j hj notag
    have n : j ∉ recentMarks S g b := by
      obtain ⟨t,r,m,e⟩ := release j hj
      intro hn
      apply notag
      refine mem_filter.mpr ⟨hj,?_⟩
      rcases mem_union.mp hn with x|x <;>
        obtain ⟨a,p⟩ := (mem_filter.mp x).2 <;> rw [e] at p <;> cases p <;> exact ⟨_,e⟩
    exact (newRate (b:=b) hu h S hj (off j hj) (i j)).trans_eq (if_neg n)
  intro j tj
  have hj := (mem_filter.mp tj).1
  exact (newRate (b:=b) hu h S hj (off j hj) (i j)).trans (by split <;> norm_num)

#print axioms cohort
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
