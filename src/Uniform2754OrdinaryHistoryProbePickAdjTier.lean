import Uniform2754OrdinaryHistoryProbePickAdjStart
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

def tier (n t k : ℕ) (f : ℕ → ℚ) :=
  category (n-t) 1 0 (fun i _ => dualTag t k (fun j => f (i+j)))

theorem graded (sub : T ⊆ S) (marks : B ⊆ T) (f : ℕ → ℚ) :
    (∑ x ∈ S.powerset,(∏ j ∈ x, if j ∈ B then (4:ℚ) else if j ∈ T then 2 else 1)*f x.card) =
      tier S.card T.card B.card f := by
  let w (j : N) : ℚ := if j ∈ B then 4 else if j ∈ T then 2 else 1
  have a : Disjoint (S \ T) T := disjoint_left.mpr (fun _ h ht => (mem_sdiff.mp h).2 ht)
  have b : (S \ T) ∪ T = S := by
    ext j
    simp only [mem_union,mem_sdiff]
    exact ⟨fun z => z.elim And.left (fun h => sub h),
      fun h => by by_cases p : j ∈ T;exact .inr p;exact .inl ⟨h,p⟩⟩
  have d (j : N) (hj : j ∈ S \ T) : w j = 1 := by
    have n := (mem_sdiff.mp hj).2
    exact (if_neg fun z => n (marks z)).trans (if_neg n)
  have x := payoutJoin a w (fun _ => 0) (fun i _ => f i)
  rw [b,oneCategory (u:=1) (l:=0) d (fun _ _ => rfl),card_sdiff_of_subset sub] at x
  have m (i : ℕ) : payout T w (fun _ => 0) (fun k _ => f (i+k)) =
      dualTag T.card B.card (fun k => f (i+k)) := by
    rw [← flagged marks]
    unfold payout
    refine sum_congr rfl fun y hy => congrArg (· * f (i+y.card)) (prod_congr rfl fun j hj => ?_)
    exact by simp only [w,if_pos (mem_powerset.mp hy hj)]
  simp_rw [m] at x
  exact x

#print axioms graded
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
