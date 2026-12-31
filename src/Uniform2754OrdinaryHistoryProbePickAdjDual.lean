import Uniform2754OrdinaryHistoryProbePickAdjMarked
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

def dualTag (n k : ℕ) (f : ℕ → ℚ) :=
  category k 4 0 (fun i _ => category (n-k) 2 0 (fun j _ => f (i+j)))

theorem flagged (sub : T ⊆ S) (f : ℕ → ℚ) :
    (∑ x ∈ S.powerset,(∏ j ∈ x, if j ∈ T then (4:ℚ) else 2)*f x.card) =
      dualTag S.card T.card f := by
  let w (j : N) : ℚ := if j ∈ T then 4 else 2
  have a : Disjoint T (S \ T) := disjoint_left.mpr (fun _ ht h => (mem_sdiff.mp h).2 ht)
  have b : T ∪ (S \ T) = S := by
    ext j
    simp only [mem_union,mem_sdiff]
    exact ⟨fun z => z.elim (fun h => sub h) And.left,
      fun h => by by_cases p : j ∈ T;exact .inl p;exact .inr ⟨h,p⟩⟩
  have x := payoutJoin a w (fun _ => 0) (fun i _ => f i)
  rw [b,oneCategory (w:=w) (z:=fun _ => 0) (u:=4) (l:=0) (fun i hi => if_pos hi) (fun _ _ => rfl)] at x
  have m (i : ℕ) : payout (S \ T) w (fun _ => 0) (fun k _ => f (i+k)) =
      category (S.card-T.card) 2 0 (fun k _ => f (i+k)) := by
    rw [oneCategory (w:=w) (z:=fun _ => 0) (u:=2) (l:=0) (fun j hj => if_neg (mem_sdiff.mp hj).2)
      (fun _ _ => rfl),card_sdiff_of_subset sub]
  simp_rw [m] at x
  exact x

#print axioms flagged
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
