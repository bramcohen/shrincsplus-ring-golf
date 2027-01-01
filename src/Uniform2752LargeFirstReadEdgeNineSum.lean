import Uniform2752LargeFirstReadEdgeNinePrice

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

theorem nine_single (w : Path) (j : ℕ) (v : Interval) (dest : distant w v.start v.src)
    (nine : v.start-j = 9) (S : Finset Arc) (m : Minimal S) (ok : S ⊆ arcs)
    (sub : S ⊆ Direct.donors) (a : Arc → ℚ) (bound : ℚ) (nn : 0 ≤ bound)
    (price : ∀ x ∈ S, Direct.far x → arcEdge w j v x ≠ 0 → arcEdge w j v x / a x ≤ bound) :
    ∑ x ∈ S, arcEdge w j v x / a x ≤ bound := by
  rw [← sum_subset (filter_subset Direct.far S) (fun x hx out => by
    have z : arcEdge w j v x = 0 := by
      by_contra nz
      exact out (mem_filter.mpr ⟨hx,nine_far w j v dest nine _ _ (mem_filter.mp (ok hx)).2 nz⟩)
    rw [z,zero_div])]
  refine Direct.single nn (Direct.far_one m sub) ?_
  intro x hx
  obtain ⟨mem,far⟩ := mem_filter.mp hx
  by_cases z : arcEdge w j v x = 0
  · rwa [z,zero_div]
  exact price x mem far z

theorem nine_direct (w : Path) (j : ℕ) (v : Interval) (dest : distant w v.start v.src)
    (nine : v.start-j = 9) (S : Finset Arc) (m : Minimal S) (ok : S ⊆ arcs) :
    ∑ x ∈ retained S, arcEdge w j v x / Direct.surcharge x ≤ 27 / 2048 := by
  have sub : retained S ⊆ S := filter_subset _ _
  have donors : retained S ⊆ Direct.donors :=
    fun _ hx => Sieve.Family.direct_valid (ok (sub hx)) (mem_filter.mp hx).2
  exact nine_single w j v dest nine _ (m.subset sub) (sub.trans ok) donors
    Direct.surcharge _ (by norm_num) (fun x hx => nine_price w j v nine x (donors hx))

#print axioms nine_single
#print axioms nine_direct
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
