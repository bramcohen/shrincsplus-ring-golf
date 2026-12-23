import Uniform2754LightFlight
import Uniform2754ChainWarmProofTraceFrameQ19

/-! UNTESTED. After importing Uniform2754ChainWarmProofTraceStreamsQ20
through Uniform2754ChainWarmProofTraceStreamsQ28, use
`noncomputable def late : LateFlight := warmLateFlight%`.
Then `late.cuts` and `late.flight` supply the two arguments to the plan.
The generated modules need not be checked into the source tree. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse
open Lean
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

/-- Resolve names at the use site so only the consumer imports the generated data. -/
macro "warmFlightRow% " q:num : term => do
  let lane (u : Nat) : MacroM Term := do
    let ns := Name.str `WarmCore.Intake.Light.Stream s!"Stream{u}Q{q.getNat}"
    let setup := mkIdent (Name.str ns "s")
    let ok := mkIdent (Name.str ns "allStages")
    `(FlightLane.ofStream $setup $ok)
  let a ← lane 16
  let b ← lane 32
  let c ← lane 64
  `((⟨$a, $b, $c⟩ : FlightRow $q))

macro "warmLateFlight%" : term =>
  `((⟨warmFlightRow% 20, warmFlightRow% 21, warmFlightRow% 22,
      warmFlightRow% 23, warmFlightRow% 24, warmFlightRow% 25,
      warmFlightRow% 26, warmFlightRow% 27, warmFlightRow% 28⟩ : LateFlight))

/-- Exercise all three projections against the last tracked stream triple. -/
noncomputable def trackedFlight19 : FlightRow 19 := warmFlightRow% 19

#print axioms trackedFlight19
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse
