import Uniform2752LightTraceStrip
import Uniform2754LightJoinedSplit
import Uniform2754LightTraceSaved
import Uniform2754ChainWarmProofTraceStream16Q13S5
import Uniform2754ChainWarmProofTraceStream32Q13S5
import Uniform2754ChainWarmProofTraceStream64Q13S5

/-! UNTESTED. The trace rows of all three widths at load 13 (`t = 12`), from the existing saved states `h0 .. h6` of
`Stream16Q13`, `Stream32Q13` and `Stream64Q13`. `rowsQ13 : forall i, TraceRows (traceSetup 12 (settingsAt 12) i)` feeds
`flight_of_trace` and `TileData.traceStrip`. The setups are `rfl`-equal to the public stream setups. No `sorry`. -/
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

theorem traceSetup_q13_16 :
    traceSetup 12 (settingsAt 12) 0 = WarmCore.Intake.Light.Stream.Stream16Q13.s := rfl

def rows_q13_16 : _root_.Uniform2754.LightNumericBill.TraceRows (traceSetup 12 (settingsAt 12) 0) := by
  rw [traceSetup_q13_16]
  exact _root_.Uniform2754.LightNumericBill.TraceRows.ofSeven
    (WarmCore.Intake.Light.Stream.Stream16Q13.w0) _ _ _ _ _ _ _ _ _ _ _ _ _
    WarmCore.Intake.Light.Stream.Stream16Q13.h0 WarmCore.Intake.Light.Stream.Stream16Q13.h1
    WarmCore.Intake.Light.Stream.Stream16Q13.h2 WarmCore.Intake.Light.Stream.Stream16Q13.h3
    WarmCore.Intake.Light.Stream.Stream16Q13.h4 WarmCore.Intake.Light.Stream.Stream16Q13.h5
    WarmCore.Intake.Light.Stream.Stream16Q13.h6

theorem traceSetup_q13_32 :
    traceSetup 12 (settingsAt 12) 1 = WarmCore.Intake.Light.Stream.Stream32Q13.s := rfl

def rows_q13_32 : _root_.Uniform2754.LightNumericBill.TraceRows (traceSetup 12 (settingsAt 12) 1) := by
  rw [traceSetup_q13_32]
  exact _root_.Uniform2754.LightNumericBill.TraceRows.ofSeven
    (WarmCore.Intake.Light.Stream.Stream32Q13.w0) _ _ _ _ _ _ _ _ _ _ _ _ _
    WarmCore.Intake.Light.Stream.Stream32Q13.h0 WarmCore.Intake.Light.Stream.Stream32Q13.h1
    WarmCore.Intake.Light.Stream.Stream32Q13.h2 WarmCore.Intake.Light.Stream.Stream32Q13.h3
    WarmCore.Intake.Light.Stream.Stream32Q13.h4 WarmCore.Intake.Light.Stream.Stream32Q13.h5
    WarmCore.Intake.Light.Stream.Stream32Q13.h6

theorem traceSetup_q13_64 :
    traceSetup 12 (settingsAt 12) 2 = WarmCore.Intake.Light.Stream.Stream64Q13.s := rfl

def rows_q13_64 : _root_.Uniform2754.LightNumericBill.TraceRows (traceSetup 12 (settingsAt 12) 2) := by
  rw [traceSetup_q13_64]
  exact _root_.Uniform2754.LightNumericBill.TraceRows.ofSeven
    (WarmCore.Intake.Light.Stream.Stream64Q13.w0) _ _ _ _ _ _ _ _ _ _ _ _ _
    WarmCore.Intake.Light.Stream.Stream64Q13.h0 WarmCore.Intake.Light.Stream.Stream64Q13.h1
    WarmCore.Intake.Light.Stream.Stream64Q13.h2 WarmCore.Intake.Light.Stream.Stream64Q13.h3
    WarmCore.Intake.Light.Stream.Stream64Q13.h4 WarmCore.Intake.Light.Stream.Stream64Q13.h5
    WarmCore.Intake.Light.Stream.Stream64Q13.h6

def rowsQ13 : (i : Fin 3) → _root_.Uniform2754.LightNumericBill.TraceRows (traceSetup 12 (settingsAt 12) i)
  | ⟨0, _⟩ => rows_q13_16
  | ⟨1, _⟩ => rows_q13_32
  | ⟨2, _⟩ => rows_q13_64

theorem flight_q13 : Reuse.Check grid (settingsAt 12) 12 :=
  flight_of_trace rowsQ13

#print axioms flight_q13
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
