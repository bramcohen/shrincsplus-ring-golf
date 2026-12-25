import Uniform2752LightTraceStrip
import Uniform2754LightJoinedSplit
import Uniform2754LightTraceSaved
import Uniform2754ChainWarmProofTraceStream16Q12S5
import Uniform2754ChainWarmProofTraceStream32Q12S5
import Uniform2754ChainWarmProofTraceStream64Q12S5

/-! UNTESTED. The trace rows of all three widths at load 12 (`t = 11`), from the existing saved states `h0 .. h6` of
`Stream16Q12`, `Stream32Q12` and `Stream64Q12`. `rowsQ12 : forall i, TraceRows (traceSetup 11 (settingsAt 11) i)` feeds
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

theorem traceSetup_q12_16 :
    traceSetup 11 (settingsAt 11) 0 = WarmCore.Intake.Light.Stream.Stream16Q12.s := rfl

def rows_q12_16 : _root_.Uniform2754.LightNumericBill.TraceRows (traceSetup 11 (settingsAt 11) 0) := by
  rw [traceSetup_q12_16]
  exact _root_.Uniform2754.LightNumericBill.TraceRows.ofSeven
    (WarmCore.Intake.Light.Stream.Stream16Q12.w0) _ _ _ _ _ _ _ _ _ _ _ _ _
    WarmCore.Intake.Light.Stream.Stream16Q12.h0 WarmCore.Intake.Light.Stream.Stream16Q12.h1
    WarmCore.Intake.Light.Stream.Stream16Q12.h2 WarmCore.Intake.Light.Stream.Stream16Q12.h3
    WarmCore.Intake.Light.Stream.Stream16Q12.h4 WarmCore.Intake.Light.Stream.Stream16Q12.h5
    WarmCore.Intake.Light.Stream.Stream16Q12.h6

theorem traceSetup_q12_32 :
    traceSetup 11 (settingsAt 11) 1 = WarmCore.Intake.Light.Stream.Stream32Q12.s := rfl

def rows_q12_32 : _root_.Uniform2754.LightNumericBill.TraceRows (traceSetup 11 (settingsAt 11) 1) := by
  rw [traceSetup_q12_32]
  exact _root_.Uniform2754.LightNumericBill.TraceRows.ofSeven
    (WarmCore.Intake.Light.Stream.Stream32Q12.w0) _ _ _ _ _ _ _ _ _ _ _ _ _
    WarmCore.Intake.Light.Stream.Stream32Q12.h0 WarmCore.Intake.Light.Stream.Stream32Q12.h1
    WarmCore.Intake.Light.Stream.Stream32Q12.h2 WarmCore.Intake.Light.Stream.Stream32Q12.h3
    WarmCore.Intake.Light.Stream.Stream32Q12.h4 WarmCore.Intake.Light.Stream.Stream32Q12.h5
    WarmCore.Intake.Light.Stream.Stream32Q12.h6

theorem traceSetup_q12_64 :
    traceSetup 11 (settingsAt 11) 2 = WarmCore.Intake.Light.Stream.Stream64Q12.s := rfl

def rows_q12_64 : _root_.Uniform2754.LightNumericBill.TraceRows (traceSetup 11 (settingsAt 11) 2) := by
  rw [traceSetup_q12_64]
  exact _root_.Uniform2754.LightNumericBill.TraceRows.ofSeven
    (WarmCore.Intake.Light.Stream.Stream64Q12.w0) _ _ _ _ _ _ _ _ _ _ _ _ _
    WarmCore.Intake.Light.Stream.Stream64Q12.h0 WarmCore.Intake.Light.Stream.Stream64Q12.h1
    WarmCore.Intake.Light.Stream.Stream64Q12.h2 WarmCore.Intake.Light.Stream.Stream64Q12.h3
    WarmCore.Intake.Light.Stream.Stream64Q12.h4 WarmCore.Intake.Light.Stream.Stream64Q12.h5
    WarmCore.Intake.Light.Stream.Stream64Q12.h6

def rowsQ12 : (i : Fin 3) → _root_.Uniform2754.LightNumericBill.TraceRows (traceSetup 11 (settingsAt 11) i)
  | ⟨0, _⟩ => rows_q12_16
  | ⟨1, _⟩ => rows_q12_32
  | ⟨2, _⟩ => rows_q12_64

theorem flight_q12 : Reuse.Check grid (settingsAt 11) 11 :=
  flight_of_trace rowsQ12

#print axioms flight_q12
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
