import Uniform2754OrdinaryHistoryProbePickAdjRelease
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


theorem recentUpper (hu : Width u) (h : regularSend g) (un : Paired.History2754Arrival.unique g)
    (S : Finset H) (off : ∀ j ∈ S,(g j).live=false) (indices : H → ℕ)
    (f : ℕ → ℚ) (pos : ∀ i,0 ≤ f i) :
    (∑ x ∈ S.powerset,(∏ j ∈ x,4096 * (g j).rate u b (indices j))*f x.card) ≤
      dualTag S.card (min 2 S.card) f := by
  have sub : recentMarks S g b ⊆ S := union_subset (filter_subset _ _) (filter_subset _ _)
  refine dualExtension sub (recentSize S un b) (min_le_right _ _)
    (fun j _ => mul_nonneg (by norm_num) (Status.ratePos ..)) ?_ ?_ f pos
  · intro j hj nt
    exact (newRate (b:=b) hu h S hj (off j hj) (indices j)).trans_eq (if_neg nt)
  intro j hj
  exact (newRate (b:=b) hu h S (sub hj) (off j (sub hj)) (indices j)).trans_eq (if_pos hj)

#print axioms recentUpper
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
