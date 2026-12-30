import Uniform2752LargeFirstReadEdgeTen
import Uniform2752LargeFirstReadEdgeSum
import Uniform2752InteriorBandSurcharges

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

theorem ten_direct (w : Path) (j : ℕ) (v : Interval) (ten : v.start-j = 10)
    (S : Finset Arc) (m : Minimal S) (ok : S ⊆ arcs) :
    ∑ x ∈ retained S, arcEdge w j v x / Direct.surcharge x ≤ 22 / 2048 := by
  have sub : retained S ⊆ S := filter_subset _ _
  have donors : retained S ⊆ Direct.donors :=
    fun _ hx => Sieve.Family.direct_valid (ok (sub hx)) (mem_filter.mp hx).2
  refine arc_sum w j v (retained S) (m.subset sub) Direct.surcharge (Direct.price (v.start-j))
    22 (by norm_num) (fun _ _ _ => ten.ge) (fun x _ => arc_price w j v x) ?_
  intro T inc minimal hit _
  rw [ten] at hit ⊢
  exact ten_any minimal (inc.trans donors) hit

theorem ten_triple (w : Path) (j : ℕ) (v : Interval) (ten : v.start-j = 10)
    (S : Finset Arc) (m : Minimal S) (early : S ⊆ Direct.early) :
    ∑ x ∈ S, arcEdge w j v x ≤ 10 / 2048 := by
  have step := arc_sum w j v S m (fun _ => 1) (fun x => (Direct.raw (v.start-j) x : ℚ))
    10 (by norm_num) (fun _ _ _ => ten.ge)
    (fun x _ lo nz => by rw [div_one]; exact (arc_support w j v x lo nz).2)
    (fun T inc minimal hit _ => by
      rw [ten] at hit ⊢
      exact ten_three minimal (inc.trans early) hit)
  simpa only [div_one] using step

#print axioms ten_direct
#print axioms ten_triple
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
