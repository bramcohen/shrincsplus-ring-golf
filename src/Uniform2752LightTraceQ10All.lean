import Uniform2752LightTraceStrip
import Uniform2754LightJoinedSplit
import Uniform2754LightTraceSaved
import Uniform2754ChainWarmProofTraceStream16Q10S5
import Uniform2754ChainWarmProofTraceStream32Q10S5
import Uniform2754ChainWarmProofTraceStream64Q10S5

/-! UNTESTED. The trace rows of all three widths at load 10 (`t = 9`), from the existing saved states `h0 .. h6` of
`Stream16Q10`, `Stream32Q10` and `Stream64Q10`. `rowsQ10 : forall i, TraceRows (traceSetup 9 (settingsAt 9) i)` feeds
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

theorem traceSetup_q10_16 :
    traceSetup 9 (settingsAt 9) 0 = WarmCore.Intake.Light.Stream.Stream16Q10.s := rfl

def rows_q10_16 : _root_.Uniform2754.LightNumericBill.TraceRows (traceSetup 9 (settingsAt 9) 0) := by
  rw [traceSetup_q10_16]
  exact _root_.Uniform2754.LightNumericBill.TraceRows.ofSeven
    (WarmCore.Intake.Light.Stream.Stream16Q10.w0) _ _ _ _ _ _ _ _ _ _ _ _ _
    WarmCore.Intake.Light.Stream.Stream16Q10.h0 WarmCore.Intake.Light.Stream.Stream16Q10.h1
    WarmCore.Intake.Light.Stream.Stream16Q10.h2 WarmCore.Intake.Light.Stream.Stream16Q10.h3
    WarmCore.Intake.Light.Stream.Stream16Q10.h4 WarmCore.Intake.Light.Stream.Stream16Q10.h5
    WarmCore.Intake.Light.Stream.Stream16Q10.h6

theorem traceSetup_q10_32 :
    traceSetup 9 (settingsAt 9) 1 = WarmCore.Intake.Light.Stream.Stream32Q10.s := rfl

def rows_q10_32 : _root_.Uniform2754.LightNumericBill.TraceRows (traceSetup 9 (settingsAt 9) 1) := by
  rw [traceSetup_q10_32]
  exact _root_.Uniform2754.LightNumericBill.TraceRows.ofSeven
    (WarmCore.Intake.Light.Stream.Stream32Q10.w0) _ _ _ _ _ _ _ _ _ _ _ _ _
    WarmCore.Intake.Light.Stream.Stream32Q10.h0 WarmCore.Intake.Light.Stream.Stream32Q10.h1
    WarmCore.Intake.Light.Stream.Stream32Q10.h2 WarmCore.Intake.Light.Stream.Stream32Q10.h3
    WarmCore.Intake.Light.Stream.Stream32Q10.h4 WarmCore.Intake.Light.Stream.Stream32Q10.h5
    WarmCore.Intake.Light.Stream.Stream32Q10.h6

theorem traceSetup_q10_64 :
    traceSetup 9 (settingsAt 9) 2 = WarmCore.Intake.Light.Stream.Stream64Q10.s := rfl

def rows_q10_64 : _root_.Uniform2754.LightNumericBill.TraceRows (traceSetup 9 (settingsAt 9) 2) := by
  rw [traceSetup_q10_64]
  exact _root_.Uniform2754.LightNumericBill.TraceRows.ofSeven
    (WarmCore.Intake.Light.Stream.Stream64Q10.w0) _ _ _ _ _ _ _ _ _ _ _ _ _
    WarmCore.Intake.Light.Stream.Stream64Q10.h0 WarmCore.Intake.Light.Stream.Stream64Q10.h1
    WarmCore.Intake.Light.Stream.Stream64Q10.h2 WarmCore.Intake.Light.Stream.Stream64Q10.h3
    WarmCore.Intake.Light.Stream.Stream64Q10.h4 WarmCore.Intake.Light.Stream.Stream64Q10.h5
    WarmCore.Intake.Light.Stream.Stream64Q10.h6

def rowsQ10 : (i : Fin 3) → _root_.Uniform2754.LightNumericBill.TraceRows (traceSetup 9 (settingsAt 9) i)
  | ⟨0, _⟩ => rows_q10_16
  | ⟨1, _⟩ => rows_q10_32
  | ⟨2, _⟩ => rows_q10_64

theorem flight_q10 : Reuse.Check grid (settingsAt 9) 9 :=
  flight_of_trace rowsQ10

#print axioms flight_q10
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
