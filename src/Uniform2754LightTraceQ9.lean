import Uniform2754LightTraceStrip
import Uniform2754LightJoinedSplit
import Uniform2754LightTraceStream64Q9

/-! UNTESTED. The load-nine consumer of `TileData.traceStrip` uses `traceSetup 8 (settingsAt 8) 2`. This is definitionally the
public setup `Stream64Q9.s` (width 64, `q = 9`, thresholds `(1, 44236361271148432429595655)`, the `64B1` and `16B7` cubes), so
`traceSetup_q9` is `rfl` and `rows_q9` transports `rows64Q9` to the setup `traceStrip` asks for. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000
namespace BankLoad
open _root_.Uniform2754.LightNumericBill (TraceRows rows64Q9)

theorem traceSetup_q9 :
    traceSetup 8 (settingsAt 8) 2 = WarmCore.Intake.Light.Stream.Stream64Q9.s := rfl

def rows_q9 : TraceRows (traceSetup 8 (settingsAt 8) 2) := by
  rw [traceSetup_q9]
  exact rows64Q9

#print axioms traceSetup_q9
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
