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

theorem regular_direct (w : Path) (j : ℕ) (v : Interval) (reg : regular w j v)
    (S : Finset Arc) (m : Minimal S) (ok : S ⊆ arcs) :
    ∑ x ∈ retained S, arcEdge w j v x / Direct.surcharge x ≤ Direct.direct (v.start-j) / 2048 := by
  have sub : retained S ⊆ S := filter_subset _ _
  have donors : retained S ⊆ Direct.donors :=
    fun _ hx => Sieve.Family.direct_valid (ok (sub hx)) (mem_filter.mp hx).2
  refine arc_sum w j v (retained S) (m.subset sub) Direct.surcharge (Direct.price (v.start-j))
    _ (Direct.Frame.direct_nonneg _) ?_ (fun x _ => arc_price w j v x) ?_
  · exact fun x hx => regular_lag w j v reg _ _ (mem_filter.mp (ok (sub hx))).2
  exact fun T inc minimal hit lo => Direct.direct_sum minimal (inc.trans donors) hit lo
    (regular_range w j v reg)

theorem regular_triple (w : Path) (j : ℕ) (v : Interval) (reg : regular w j v)
    (S : Finset Arc) (m : Minimal S) (ok : S ⊆ arcs) (early : S ⊆ Direct.early) :
    ∑ x ∈ S, arcEdge w j v x ≤ Direct.tripleDirect (v.start-j) / 2048 := by
  have step := arc_sum w j v S m (fun _ => 1) (fun x => (Direct.raw (v.start-j) x : ℚ))
    _ (Direct.Frame.triple_nonneg (v.start-j))
    (fun x hx => regular_lag w j v reg _ _ (mem_filter.mp (ok hx)).2)
    (fun x _ lo nz => by rw [div_one]; exact (arc_support w j v x lo nz).2)
    (fun T inc minimal hit lo => Direct.triple_sum minimal (inc.trans early) hit lo
      (regular_range w j v reg))
  simpa only [div_one] using step

#print axioms regular_direct
#print axioms regular_triple
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
