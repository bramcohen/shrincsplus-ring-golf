import Uniform2752LightTraceStrip
import Uniform2754LightJoinedSplit
import Uniform2754LightTraceSaved
import Uniform2754ChainWarmProofTraceStream16Q15S5
import Uniform2754ChainWarmProofTraceStream32Q15S5
import Uniform2754ChainWarmProofTraceStream64Q15S5

/-! UNTESTED. The trace rows of all three widths at load 15 (`t = 14`), from the existing saved states `h0 .. h6` of
`Stream16Q15`, `Stream32Q15` and `Stream64Q15`. `rowsQ15 : forall i, TraceRows (traceSetup 14 (settingsAt 14) i)` feeds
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

theorem traceSetup_q15_16 :
    traceSetup 14 (settingsAt 14) 0 = WarmCore.Intake.Light.Stream.Stream16Q15.s := rfl

def rows_q15_16 : _root_.Uniform2754.LightNumericBill.TraceRows (traceSetup 14 (settingsAt 14) 0) := by
  rw [traceSetup_q15_16]
  exact _root_.Uniform2754.LightNumericBill.TraceRows.ofSeven
    (WarmCore.Intake.Light.Stream.Stream16Q15.w0) _ _ _ _ _ _ _ _ _ _ _ _ _
    WarmCore.Intake.Light.Stream.Stream16Q15.h0 WarmCore.Intake.Light.Stream.Stream16Q15.h1
    WarmCore.Intake.Light.Stream.Stream16Q15.h2 WarmCore.Intake.Light.Stream.Stream16Q15.h3
    WarmCore.Intake.Light.Stream.Stream16Q15.h4 WarmCore.Intake.Light.Stream.Stream16Q15.h5
    WarmCore.Intake.Light.Stream.Stream16Q15.h6

theorem traceSetup_q15_32 :
    traceSetup 14 (settingsAt 14) 1 = WarmCore.Intake.Light.Stream.Stream32Q15.s := rfl

def rows_q15_32 : _root_.Uniform2754.LightNumericBill.TraceRows (traceSetup 14 (settingsAt 14) 1) := by
  rw [traceSetup_q15_32]
  exact _root_.Uniform2754.LightNumericBill.TraceRows.ofSeven
    (WarmCore.Intake.Light.Stream.Stream32Q15.w0) _ _ _ _ _ _ _ _ _ _ _ _ _
    WarmCore.Intake.Light.Stream.Stream32Q15.h0 WarmCore.Intake.Light.Stream.Stream32Q15.h1
    WarmCore.Intake.Light.Stream.Stream32Q15.h2 WarmCore.Intake.Light.Stream.Stream32Q15.h3
    WarmCore.Intake.Light.Stream.Stream32Q15.h4 WarmCore.Intake.Light.Stream.Stream32Q15.h5
    WarmCore.Intake.Light.Stream.Stream32Q15.h6

theorem traceSetup_q15_64 :
    traceSetup 14 (settingsAt 14) 2 = WarmCore.Intake.Light.Stream.Stream64Q15.s := rfl

def rows_q15_64 : _root_.Uniform2754.LightNumericBill.TraceRows (traceSetup 14 (settingsAt 14) 2) := by
  rw [traceSetup_q15_64]
  exact _root_.Uniform2754.LightNumericBill.TraceRows.ofSeven
    (WarmCore.Intake.Light.Stream.Stream64Q15.w0) _ _ _ _ _ _ _ _ _ _ _ _ _
    WarmCore.Intake.Light.Stream.Stream64Q15.h0 WarmCore.Intake.Light.Stream.Stream64Q15.h1
    WarmCore.Intake.Light.Stream.Stream64Q15.h2 WarmCore.Intake.Light.Stream.Stream64Q15.h3
    WarmCore.Intake.Light.Stream.Stream64Q15.h4 WarmCore.Intake.Light.Stream.Stream64Q15.h5
    WarmCore.Intake.Light.Stream.Stream64Q15.h6

def rowsQ15 : (i : Fin 3) → _root_.Uniform2754.LightNumericBill.TraceRows (traceSetup 14 (settingsAt 14) i)
  | ⟨0, _⟩ => rows_q15_16
  | ⟨1, _⟩ => rows_q15_32
  | ⟨2, _⟩ => rows_q15_64

theorem flight_q15 : Reuse.Check grid (settingsAt 14) 14 :=
  flight_of_trace rowsQ15

#print axioms flight_q15
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
