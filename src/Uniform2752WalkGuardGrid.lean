import Uniform2752WalkGuardReady
import Uniform2754ChainWarmProofTraceReady

/-! Statement and proofs; built by the lead before landing.

WalkGuard, §5 of the note Uniform2754WorkerThreeWalkGuard: the books `grid` of the capped warm
chain are the four cube data `Cube16B1`, `Cube32B1`, `Cube64B1` and `Cube16B7`, so the four links
of `check_of_links` and `ready_of_links` hold by `rfl`. `check_grid` and `ready_grid` are the
replaced `Reuse.Check grid cuts t` and `Reuse.ready grid cuts t`, for every load and threshold
table, with no flight or table hypothesis. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 32000

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)

namespace Reuse

theorem check_grid (cuts : Thresholds) (t : Fin 28) : Check grid cuts t :=
  check_of_links grid rfl rfl rfl rfl cuts t

theorem ready_grid (cuts : Thresholds) (t : Fin 28) : _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.ready grid cuts t :=
  ready_of_links grid rfl rfl rfl rfl cuts t

#print axioms check_grid
#print axioms ready_grid
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
