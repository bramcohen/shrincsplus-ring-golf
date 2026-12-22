import Uniform2754LateProductEndRoot
import Uniform2754LateProductSeries
import Uniform2754LateProductLastAll

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
open Finset PooledRows Ordered.Census
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.SheetMass
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 20000

open Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.PacketCounts
open _root_.Uniform2754.LateProduct
open Reentry.Paired.Forest.Single.Prefix.Mixed.Ending

theorem weightedIncomplete_of_series
    (series : ∀ n u c, Width u → 7 ≤ n → n ≤ 28 → c < 2 → SeriesChecks n u c) :
    pooled incomplete ≤ (384789314 : ℚ) := by
  refine weightedIncomplete_of_root (root_of_last
    (fun _ _ _ hu lo hn hc => terminal_all hu lo hn hc)
    (fun n u c hu lo hn hc => (series n u c hu lo hn hc).terminal_setup) ?_)
  intro n u c hu lo hn hc hs last
  have start := @series_start n u c (normalizer u n) (finalPage n u c (PacketCounts.tariff n u c))
    hu hn lo hc hs (series n u c hu lo hn hc)
  unfold stepCost at start
  unfold LastRows at last
  exact start last

#print axioms weightedIncomplete_of_series
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
