import Uniform2752LightTraceStrip
import Uniform2754LightJoinedSplit
import Uniform2754LightTraceSaved
import Uniform2754ChainWarmProofTraceStream16Q16S5
import Uniform2754ChainWarmProofTraceStream32Q16S5
import Uniform2754ChainWarmProofTraceStream64Q16S5

/-! UNTESTED. The trace rows of all three widths at load 16 (`t = 15`), from the existing saved states `h0 .. h6` of
`Stream16Q16`, `Stream32Q16` and `Stream64Q16`. `rowsQ16 : forall i, TraceRows (traceSetup 15 (settingsAt 15) i)` feeds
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

theorem traceSetup_q16_16 :
    traceSetup 15 (settingsAt 15) 0 = WarmCore.Intake.Light.Stream.Stream16Q16.s := rfl

def rows_q16_16 : _root_.Uniform2754.LightNumericBill.TraceRows (traceSetup 15 (settingsAt 15) 0) := by
  rw [traceSetup_q16_16]
  exact _root_.Uniform2754.LightNumericBill.TraceRows.ofSeven
    (WarmCore.Intake.Light.Stream.Stream16Q16.w0) _ _ _ _ _ _ _ _ _ _ _ _ _
    WarmCore.Intake.Light.Stream.Stream16Q16.h0 WarmCore.Intake.Light.Stream.Stream16Q16.h1
    WarmCore.Intake.Light.Stream.Stream16Q16.h2 WarmCore.Intake.Light.Stream.Stream16Q16.h3
    WarmCore.Intake.Light.Stream.Stream16Q16.h4 WarmCore.Intake.Light.Stream.Stream16Q16.h5
    WarmCore.Intake.Light.Stream.Stream16Q16.h6

theorem traceSetup_q16_32 :
    traceSetup 15 (settingsAt 15) 1 = WarmCore.Intake.Light.Stream.Stream32Q16.s := rfl

def rows_q16_32 : _root_.Uniform2754.LightNumericBill.TraceRows (traceSetup 15 (settingsAt 15) 1) := by
  rw [traceSetup_q16_32]
  exact _root_.Uniform2754.LightNumericBill.TraceRows.ofSeven
    (WarmCore.Intake.Light.Stream.Stream32Q16.w0) _ _ _ _ _ _ _ _ _ _ _ _ _
    WarmCore.Intake.Light.Stream.Stream32Q16.h0 WarmCore.Intake.Light.Stream.Stream32Q16.h1
    WarmCore.Intake.Light.Stream.Stream32Q16.h2 WarmCore.Intake.Light.Stream.Stream32Q16.h3
    WarmCore.Intake.Light.Stream.Stream32Q16.h4 WarmCore.Intake.Light.Stream.Stream32Q16.h5
    WarmCore.Intake.Light.Stream.Stream32Q16.h6

theorem traceSetup_q16_64 :
    traceSetup 15 (settingsAt 15) 2 = WarmCore.Intake.Light.Stream.Stream64Q16.s := rfl

def rows_q16_64 : _root_.Uniform2754.LightNumericBill.TraceRows (traceSetup 15 (settingsAt 15) 2) := by
  rw [traceSetup_q16_64]
  exact _root_.Uniform2754.LightNumericBill.TraceRows.ofSeven
    (WarmCore.Intake.Light.Stream.Stream64Q16.w0) _ _ _ _ _ _ _ _ _ _ _ _ _
    WarmCore.Intake.Light.Stream.Stream64Q16.h0 WarmCore.Intake.Light.Stream.Stream64Q16.h1
    WarmCore.Intake.Light.Stream.Stream64Q16.h2 WarmCore.Intake.Light.Stream.Stream64Q16.h3
    WarmCore.Intake.Light.Stream.Stream64Q16.h4 WarmCore.Intake.Light.Stream.Stream64Q16.h5
    WarmCore.Intake.Light.Stream.Stream64Q16.h6

def rowsQ16 : (i : Fin 3) → _root_.Uniform2754.LightNumericBill.TraceRows (traceSetup 15 (settingsAt 15) i)
  | ⟨0, _⟩ => rows_q16_16
  | ⟨1, _⟩ => rows_q16_32
  | ⟨2, _⟩ => rows_q16_64

theorem flight_q16 : Reuse.Check grid (settingsAt 15) 15 :=
  flight_of_trace rowsQ16

#print axioms flight_q16
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
