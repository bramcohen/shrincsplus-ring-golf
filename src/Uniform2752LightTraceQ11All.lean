import Uniform2752LightTraceStrip
import Uniform2754LightJoinedSplit
import Uniform2754LightTraceSaved
import Uniform2754ChainWarmProofTraceStream16Q11S5
import Uniform2754ChainWarmProofTraceStream32Q11S5
import Uniform2754ChainWarmProofTraceStream64Q11S5

/-! UNTESTED. The trace rows of all three widths at load 11 (`t = 10`), from the existing saved states `h0 .. h6` of
`Stream16Q11`, `Stream32Q11` and `Stream64Q11`. `rowsQ11 : forall i, TraceRows (traceSetup 10 (settingsAt 10) i)` feeds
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

theorem traceSetup_q11_16 :
    traceSetup 10 (settingsAt 10) 0 = WarmCore.Intake.Light.Stream.Stream16Q11.s := rfl

def rows_q11_16 : _root_.Uniform2754.LightNumericBill.TraceRows (traceSetup 10 (settingsAt 10) 0) := by
  rw [traceSetup_q11_16]
  exact _root_.Uniform2754.LightNumericBill.TraceRows.ofSeven
    (WarmCore.Intake.Light.Stream.Stream16Q11.w0) _ _ _ _ _ _ _ _ _ _ _ _ _
    WarmCore.Intake.Light.Stream.Stream16Q11.h0 WarmCore.Intake.Light.Stream.Stream16Q11.h1
    WarmCore.Intake.Light.Stream.Stream16Q11.h2 WarmCore.Intake.Light.Stream.Stream16Q11.h3
    WarmCore.Intake.Light.Stream.Stream16Q11.h4 WarmCore.Intake.Light.Stream.Stream16Q11.h5
    WarmCore.Intake.Light.Stream.Stream16Q11.h6

theorem traceSetup_q11_32 :
    traceSetup 10 (settingsAt 10) 1 = WarmCore.Intake.Light.Stream.Stream32Q11.s := rfl

def rows_q11_32 : _root_.Uniform2754.LightNumericBill.TraceRows (traceSetup 10 (settingsAt 10) 1) := by
  rw [traceSetup_q11_32]
  exact _root_.Uniform2754.LightNumericBill.TraceRows.ofSeven
    (WarmCore.Intake.Light.Stream.Stream32Q11.w0) _ _ _ _ _ _ _ _ _ _ _ _ _
    WarmCore.Intake.Light.Stream.Stream32Q11.h0 WarmCore.Intake.Light.Stream.Stream32Q11.h1
    WarmCore.Intake.Light.Stream.Stream32Q11.h2 WarmCore.Intake.Light.Stream.Stream32Q11.h3
    WarmCore.Intake.Light.Stream.Stream32Q11.h4 WarmCore.Intake.Light.Stream.Stream32Q11.h5
    WarmCore.Intake.Light.Stream.Stream32Q11.h6

theorem traceSetup_q11_64 :
    traceSetup 10 (settingsAt 10) 2 = WarmCore.Intake.Light.Stream.Stream64Q11.s := rfl

def rows_q11_64 : _root_.Uniform2754.LightNumericBill.TraceRows (traceSetup 10 (settingsAt 10) 2) := by
  rw [traceSetup_q11_64]
  exact _root_.Uniform2754.LightNumericBill.TraceRows.ofSeven
    (WarmCore.Intake.Light.Stream.Stream64Q11.w0) _ _ _ _ _ _ _ _ _ _ _ _ _
    WarmCore.Intake.Light.Stream.Stream64Q11.h0 WarmCore.Intake.Light.Stream.Stream64Q11.h1
    WarmCore.Intake.Light.Stream.Stream64Q11.h2 WarmCore.Intake.Light.Stream.Stream64Q11.h3
    WarmCore.Intake.Light.Stream.Stream64Q11.h4 WarmCore.Intake.Light.Stream.Stream64Q11.h5
    WarmCore.Intake.Light.Stream.Stream64Q11.h6

def rowsQ11 : (i : Fin 3) → _root_.Uniform2754.LightNumericBill.TraceRows (traceSetup 10 (settingsAt 10) i)
  | ⟨0, _⟩ => rows_q11_16
  | ⟨1, _⟩ => rows_q11_32
  | ⟨2, _⟩ => rows_q11_64

theorem flight_q11 : Reuse.Check grid (settingsAt 10) 10 :=
  flight_of_trace rowsQ11

#print axioms flight_q11
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
