import Uniform2752LargeFirstReadOrdinaryMenu

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

namespace Board

theorem direct_pair {Y : Type} [DecidableEq Y] (u v : Y) (ne : u ≠ v)
    (P a : Y → ℚ) (H : ℚ) (hn : 0 ≤ H) (ha : ∀ i, 0 ≤ a i)
    (both : P u + P v ≤ H) (left : P u ≤ H * a u) (right : P v ≤ H * a v)
    (R : Finset Y) :
    (if R ⊆ {u} then P u else 0) + (if R ⊆ {v} then P v else 0) ≤
      H * ∏ i ∈ R, a i := by
  by_cases empty : R = ∅
  · simpa [empty] using both
  have exact_one (x : Y) (sub : R ⊆ {x}) : R = {x} := by
    obtain ⟨z,hz⟩ := nonempty_iff_ne_empty.mpr empty
    have eq : z = x := mem_singleton.mp (sub hz)
    exact Subset.antisymm sub (singleton_subset_iff.mpr (eq ▸ hz))
  by_cases l : R ⊆ {u}
  · simpa [exact_one u l,ne] using left
  by_cases r : R ⊆ {v}
  · simpa [exact_one v r,ne.symm] using right
  rw [if_neg l,if_neg r,add_zero]
  exact mul_nonneg hn (prod_nonneg fun _ _ => ha _)

#print axioms direct_pair
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
