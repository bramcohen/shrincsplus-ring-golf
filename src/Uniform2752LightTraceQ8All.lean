import Uniform2752LightTraceStrip
import Uniform2754LightJoinedSplit
import Uniform2754LightTraceSaved
import Uniform2754ChainWarmProofTraceStream16Q8S5
import Uniform2754ChainWarmProofTraceStream32Q8S5
import Uniform2754ChainWarmProofTraceStream64Q8S5

/-! UNTESTED. The trace rows of all three widths at load 8 (`t = 7`), from the existing saved states `h0 .. h6` of
`Stream16Q8`, `Stream32Q8` and `Stream64Q8`. `rowsQ8 : forall i, TraceRows (traceSetup 7 (settingsAt 7) i)` feeds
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

theorem traceSetup_q8_16 :
    traceSetup 7 (settingsAt 7) 0 = WarmCore.Intake.Light.Stream.Stream16Q8.s := rfl

def rows_q8_16 : _root_.Uniform2754.LightNumericBill.TraceRows (traceSetup 7 (settingsAt 7) 0) := by
  rw [traceSetup_q8_16]
  exact _root_.Uniform2754.LightNumericBill.TraceRows.ofSeven
    (WarmCore.Intake.Light.Stream.Stream16Q8.w0) _ _ _ _ _ _ _ _ _ _ _ _ _
    WarmCore.Intake.Light.Stream.Stream16Q8.h0 WarmCore.Intake.Light.Stream.Stream16Q8.h1
    WarmCore.Intake.Light.Stream.Stream16Q8.h2 WarmCore.Intake.Light.Stream.Stream16Q8.h3
    WarmCore.Intake.Light.Stream.Stream16Q8.h4 WarmCore.Intake.Light.Stream.Stream16Q8.h5
    WarmCore.Intake.Light.Stream.Stream16Q8.h6

theorem traceSetup_q8_32 :
    traceSetup 7 (settingsAt 7) 1 = WarmCore.Intake.Light.Stream.Stream32Q8.s := rfl

def rows_q8_32 : _root_.Uniform2754.LightNumericBill.TraceRows (traceSetup 7 (settingsAt 7) 1) := by
  rw [traceSetup_q8_32]
  exact _root_.Uniform2754.LightNumericBill.TraceRows.ofSeven
    (WarmCore.Intake.Light.Stream.Stream32Q8.w0) _ _ _ _ _ _ _ _ _ _ _ _ _
    WarmCore.Intake.Light.Stream.Stream32Q8.h0 WarmCore.Intake.Light.Stream.Stream32Q8.h1
    WarmCore.Intake.Light.Stream.Stream32Q8.h2 WarmCore.Intake.Light.Stream.Stream32Q8.h3
    WarmCore.Intake.Light.Stream.Stream32Q8.h4 WarmCore.Intake.Light.Stream.Stream32Q8.h5
    WarmCore.Intake.Light.Stream.Stream32Q8.h6

theorem traceSetup_q8_64 :
    traceSetup 7 (settingsAt 7) 2 = WarmCore.Intake.Light.Stream.Stream64Q8.s := rfl

def rows_q8_64 : _root_.Uniform2754.LightNumericBill.TraceRows (traceSetup 7 (settingsAt 7) 2) := by
  rw [traceSetup_q8_64]
  exact _root_.Uniform2754.LightNumericBill.TraceRows.ofSeven
    (WarmCore.Intake.Light.Stream.Stream64Q8.w0) _ _ _ _ _ _ _ _ _ _ _ _ _
    WarmCore.Intake.Light.Stream.Stream64Q8.h0 WarmCore.Intake.Light.Stream.Stream64Q8.h1
    WarmCore.Intake.Light.Stream.Stream64Q8.h2 WarmCore.Intake.Light.Stream.Stream64Q8.h3
    WarmCore.Intake.Light.Stream.Stream64Q8.h4 WarmCore.Intake.Light.Stream.Stream64Q8.h5
    WarmCore.Intake.Light.Stream.Stream64Q8.h6

def rowsQ8 : (i : Fin 3) → _root_.Uniform2754.LightNumericBill.TraceRows (traceSetup 7 (settingsAt 7) i)
  | ⟨0, _⟩ => rows_q8_16
  | ⟨1, _⟩ => rows_q8_32
  | ⟨2, _⟩ => rows_q8_64

theorem flight_q8 : Reuse.Check grid (settingsAt 7) 7 :=
  flight_of_trace rowsQ8

#print axioms flight_q8
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
