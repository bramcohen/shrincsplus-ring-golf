import Uniform2752LightTraceStrip
import Uniform2754LightJoinedSplit
import Uniform2754LightTraceSaved
import Uniform2754ChainWarmProofTraceStream16Q17S5
import Uniform2754ChainWarmProofTraceStream32Q17S5
import Uniform2754ChainWarmProofTraceStream64Q17S5

/-! UNTESTED. The trace rows of all three widths at load 17 (`t = 16`), from the existing saved states `h0 .. h6` of
`Stream16Q17`, `Stream32Q17` and `Stream64Q17`. `rowsQ17 : forall i, TraceRows (traceSetup 16 (settingsAt 16) i)` feeds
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

theorem traceSetup_q17_16 :
    traceSetup 16 (settingsAt 16) 0 = WarmCore.Intake.Light.Stream.Stream16Q17.s := rfl

def rows_q17_16 : _root_.Uniform2754.LightNumericBill.TraceRows (traceSetup 16 (settingsAt 16) 0) := by
  rw [traceSetup_q17_16]
  exact _root_.Uniform2754.LightNumericBill.TraceRows.ofSeven
    (WarmCore.Intake.Light.Stream.Stream16Q17.w0) _ _ _ _ _ _ _ _ _ _ _ _ _
    WarmCore.Intake.Light.Stream.Stream16Q17.h0 WarmCore.Intake.Light.Stream.Stream16Q17.h1
    WarmCore.Intake.Light.Stream.Stream16Q17.h2 WarmCore.Intake.Light.Stream.Stream16Q17.h3
    WarmCore.Intake.Light.Stream.Stream16Q17.h4 WarmCore.Intake.Light.Stream.Stream16Q17.h5
    WarmCore.Intake.Light.Stream.Stream16Q17.h6

theorem traceSetup_q17_32 :
    traceSetup 16 (settingsAt 16) 1 = WarmCore.Intake.Light.Stream.Stream32Q17.s := rfl

def rows_q17_32 : _root_.Uniform2754.LightNumericBill.TraceRows (traceSetup 16 (settingsAt 16) 1) := by
  rw [traceSetup_q17_32]
  exact _root_.Uniform2754.LightNumericBill.TraceRows.ofSeven
    (WarmCore.Intake.Light.Stream.Stream32Q17.w0) _ _ _ _ _ _ _ _ _ _ _ _ _
    WarmCore.Intake.Light.Stream.Stream32Q17.h0 WarmCore.Intake.Light.Stream.Stream32Q17.h1
    WarmCore.Intake.Light.Stream.Stream32Q17.h2 WarmCore.Intake.Light.Stream.Stream32Q17.h3
    WarmCore.Intake.Light.Stream.Stream32Q17.h4 WarmCore.Intake.Light.Stream.Stream32Q17.h5
    WarmCore.Intake.Light.Stream.Stream32Q17.h6

theorem traceSetup_q17_64 :
    traceSetup 16 (settingsAt 16) 2 = WarmCore.Intake.Light.Stream.Stream64Q17.s := rfl

def rows_q17_64 : _root_.Uniform2754.LightNumericBill.TraceRows (traceSetup 16 (settingsAt 16) 2) := by
  rw [traceSetup_q17_64]
  exact _root_.Uniform2754.LightNumericBill.TraceRows.ofSeven
    (WarmCore.Intake.Light.Stream.Stream64Q17.w0) _ _ _ _ _ _ _ _ _ _ _ _ _
    WarmCore.Intake.Light.Stream.Stream64Q17.h0 WarmCore.Intake.Light.Stream.Stream64Q17.h1
    WarmCore.Intake.Light.Stream.Stream64Q17.h2 WarmCore.Intake.Light.Stream.Stream64Q17.h3
    WarmCore.Intake.Light.Stream.Stream64Q17.h4 WarmCore.Intake.Light.Stream.Stream64Q17.h5
    WarmCore.Intake.Light.Stream.Stream64Q17.h6

def rowsQ17 : (i : Fin 3) → _root_.Uniform2754.LightNumericBill.TraceRows (traceSetup 16 (settingsAt 16) i)
  | ⟨0, _⟩ => rows_q17_16
  | ⟨1, _⟩ => rows_q17_32
  | ⟨2, _⟩ => rows_q17_64

theorem flight_q17 : Reuse.Check grid (settingsAt 16) 16 :=
  flight_of_trace rowsQ17

#print axioms flight_q17
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
