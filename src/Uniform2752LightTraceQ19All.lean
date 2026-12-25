import Uniform2752LightTraceStrip
import Uniform2754LightJoinedSplit
import Uniform2754LightTraceSaved
import Uniform2754ChainWarmProofTraceStream16Q19S5
import Uniform2754ChainWarmProofTraceStream32Q19S5
import Uniform2754ChainWarmProofTraceStream64Q19S5

/-! UNTESTED. The trace rows of all three widths at load 19 (`t = 18`), from the existing saved states `h0 .. h6` of
`Stream16Q19`, `Stream32Q19` and `Stream64Q19`. `rowsQ19 : forall i, TraceRows (traceSetup 18 (settingsAt 18) i)` feeds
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

theorem traceSetup_q19_16 :
    traceSetup 18 (settingsAt 18) 0 = WarmCore.Intake.Light.Stream.Stream16Q19.s := rfl

def rows_q19_16 : _root_.Uniform2754.LightNumericBill.TraceRows (traceSetup 18 (settingsAt 18) 0) := by
  rw [traceSetup_q19_16]
  exact _root_.Uniform2754.LightNumericBill.TraceRows.ofSeven
    (WarmCore.Intake.Light.Stream.Stream16Q19.w0) _ _ _ _ _ _ _ _ _ _ _ _ _
    WarmCore.Intake.Light.Stream.Stream16Q19.h0 WarmCore.Intake.Light.Stream.Stream16Q19.h1
    WarmCore.Intake.Light.Stream.Stream16Q19.h2 WarmCore.Intake.Light.Stream.Stream16Q19.h3
    WarmCore.Intake.Light.Stream.Stream16Q19.h4 WarmCore.Intake.Light.Stream.Stream16Q19.h5
    WarmCore.Intake.Light.Stream.Stream16Q19.h6

theorem traceSetup_q19_32 :
    traceSetup 18 (settingsAt 18) 1 = WarmCore.Intake.Light.Stream.Stream32Q19.s := rfl

def rows_q19_32 : _root_.Uniform2754.LightNumericBill.TraceRows (traceSetup 18 (settingsAt 18) 1) := by
  rw [traceSetup_q19_32]
  exact _root_.Uniform2754.LightNumericBill.TraceRows.ofSeven
    (WarmCore.Intake.Light.Stream.Stream32Q19.w0) _ _ _ _ _ _ _ _ _ _ _ _ _
    WarmCore.Intake.Light.Stream.Stream32Q19.h0 WarmCore.Intake.Light.Stream.Stream32Q19.h1
    WarmCore.Intake.Light.Stream.Stream32Q19.h2 WarmCore.Intake.Light.Stream.Stream32Q19.h3
    WarmCore.Intake.Light.Stream.Stream32Q19.h4 WarmCore.Intake.Light.Stream.Stream32Q19.h5
    WarmCore.Intake.Light.Stream.Stream32Q19.h6

theorem traceSetup_q19_64 :
    traceSetup 18 (settingsAt 18) 2 = WarmCore.Intake.Light.Stream.Stream64Q19.s := rfl

def rows_q19_64 : _root_.Uniform2754.LightNumericBill.TraceRows (traceSetup 18 (settingsAt 18) 2) := by
  rw [traceSetup_q19_64]
  exact _root_.Uniform2754.LightNumericBill.TraceRows.ofSeven
    (WarmCore.Intake.Light.Stream.Stream64Q19.w0) _ _ _ _ _ _ _ _ _ _ _ _ _
    WarmCore.Intake.Light.Stream.Stream64Q19.h0 WarmCore.Intake.Light.Stream.Stream64Q19.h1
    WarmCore.Intake.Light.Stream.Stream64Q19.h2 WarmCore.Intake.Light.Stream.Stream64Q19.h3
    WarmCore.Intake.Light.Stream.Stream64Q19.h4 WarmCore.Intake.Light.Stream.Stream64Q19.h5
    WarmCore.Intake.Light.Stream.Stream64Q19.h6

def rowsQ19 : (i : Fin 3) → _root_.Uniform2754.LightNumericBill.TraceRows (traceSetup 18 (settingsAt 18) i)
  | ⟨0, _⟩ => rows_q19_16
  | ⟨1, _⟩ => rows_q19_32
  | ⟨2, _⟩ => rows_q19_64

theorem flight_q19 : Reuse.Check grid (settingsAt 18) 18 :=
  flight_of_trace rowsQ19

#print axioms flight_q19
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
