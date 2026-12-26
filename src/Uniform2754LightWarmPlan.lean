import Uniform2754LightFlight
import Uniform2754LightPlanSix

/-! UNTESTED. The pair-rate correction exports Temperature.selected in
Uniform2754ChainRimWarmSelected. Resolve that theorem in the consumer so this
module also imports on a tree awaiting the correction.

With late : Reuse.LateFlight, replace the first four arguments of ofGrid,
ofRows or ofSix by the following application, for example
`(warmPlan% PackedPlan.ofRows K late) depth base rows cap checked totals room`.
The remaining row and budget obligations are unchanged. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Lean
open PhysicalSum.ChainRim.Temperature (Current)

/-- Require the corrected rate theorem at the exact type used by the plan. -/
macro "warmCurrent%" : term => do
  let proof := mkIdent `Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.Temperature.selected
  `(($proof : Current))

/-- Take the thresholds and their check from the same stream triples. -/
macro "warmPlan% " make:ident policy:term:max late:term:max : term =>
  `(($make warmCurrent% $policy (Reuse.LateFlight.cuts $late) (Reuse.LateFlight.flight $late)))

#print axioms Reuse.LateFlight.flight
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
