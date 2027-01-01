import Uniform2752LargeFirstReadEdgeHit
import Uniform2752InteriorBandRemnant

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open BoundaryFrame Donor
namespace Board

open Sieve.Large

theorem arc_sum (w : Path) (j : ℕ) (v : Interval)
    (S : Finset Arc) (m : Minimal S)
    (a p : Arc → ℚ) (bound : ℚ) (nn : 0 ≤ bound)
    (lag : ∀ x ∈ S, arcEdge w j v x ≠ 0 → 10 ≤ v.start-j)
    (price : ∀ x ∈ S, 10 ≤ v.start-j → arcEdge w j v x ≠ 0 →
      arcEdge w j v x / a x ≤ p x / 2048)
    (table : ∀ T ⊆ S, Minimal T →
      (∀ x ∈ T, Direct.Hit (v.start-j) (destination w j v) x) →
      10 ≤ v.start-j → ∑ x ∈ T, p x ≤ bound) :
    ∑ x ∈ S, arcEdge w j v x / a x ≤ bound / 2048 := by
  let T := S.filter fun x => arcEdge w j v x ≠ 0
  have sub : T ⊆ S := filter_subset _ _
  have nz (x : Arc) (hx : x ∈ T) : arcEdge w j v x ≠ 0 := (mem_filter.mp hx).2
  rw [← sum_subset sub (fun x hx out => by
    rw [show arcEdge w j v x = 0 from by
      by_contra ne
      exact out (mem_filter.mpr ⟨hx,ne⟩),zero_div])]
  by_cases pos : T.Nonempty
  · obtain ⟨x,hx⟩ := pos
    have lo := lag x (sub hx) (nz x hx)
    refine (sum_le_sum fun x hx => price x (sub hx) lo (nz x hx)).trans ?_
    rw [← sum_div]
    exact div_le_div_of_nonneg_right (table T sub (m.subset sub)
      (fun x hx => (arc_support w j v x lo (nz x hx)).1) lo) (by norm_num)
  rw [not_nonempty_iff_eq_empty.mp pos,sum_empty]
  exact div_nonneg nn (by norm_num)

#print axioms arc_sum
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
