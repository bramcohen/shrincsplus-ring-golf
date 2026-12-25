import Uniform2752LightTraceQ9
import Uniform2754ChainWarmProofTraceStream16Q9S5
import Uniform2754ChainWarmProofTraceStream32Q9S5

/-! UNTESTED. The trace rows of all three widths at load nine, from the existing saved states `h0 .. h6` of `Stream16Q9`,
`Stream32Q9` and `Stream64Q9`. `rowsQ9 : forall i, TraceRows (traceSetup 8 (settingsAt 8) i)` is what `flight_of_trace` needs
at load nine and what `TileData.traceStrip` needs for each `i`. The setups are `rfl`-equal to the public stream setups. No `sorry`. -/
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
open _root_.Uniform2754.LightNumericBill (TraceRows)

theorem traceSetup_q9_16 :
    traceSetup 8 (settingsAt 8) 0 = WarmCore.Intake.Light.Stream.Stream16Q9.s := rfl

theorem traceSetup_q9_32 :
    traceSetup 8 (settingsAt 8) 1 = WarmCore.Intake.Light.Stream.Stream32Q9.s := rfl

def rows_q9_16 : TraceRows (traceSetup 8 (settingsAt 8) 0) := by
  rw [traceSetup_q9_16]
  exact _root_.Uniform2754.LightNumericBill.TraceRows.ofSeven
    (WarmCore.Intake.Light.Stream.Stream16Q9.w0) _ _ _ _ _ _ _ _ _ _ _ _ _
    WarmCore.Intake.Light.Stream.Stream16Q9.h0 WarmCore.Intake.Light.Stream.Stream16Q9.h1
    WarmCore.Intake.Light.Stream.Stream16Q9.h2 WarmCore.Intake.Light.Stream.Stream16Q9.h3
    WarmCore.Intake.Light.Stream.Stream16Q9.h4 WarmCore.Intake.Light.Stream.Stream16Q9.h5
    WarmCore.Intake.Light.Stream.Stream16Q9.h6

def rows_q9_32 : TraceRows (traceSetup 8 (settingsAt 8) 1) := by
  rw [traceSetup_q9_32]
  exact _root_.Uniform2754.LightNumericBill.TraceRows.ofSeven
    (WarmCore.Intake.Light.Stream.Stream32Q9.w0) _ _ _ _ _ _ _ _ _ _ _ _ _
    WarmCore.Intake.Light.Stream.Stream32Q9.h0 WarmCore.Intake.Light.Stream.Stream32Q9.h1
    WarmCore.Intake.Light.Stream.Stream32Q9.h2 WarmCore.Intake.Light.Stream.Stream32Q9.h3
    WarmCore.Intake.Light.Stream.Stream32Q9.h4 WarmCore.Intake.Light.Stream.Stream32Q9.h5
    WarmCore.Intake.Light.Stream.Stream32Q9.h6

def rowsQ9 : (i : Fin 3) → TraceRows (traceSetup 8 (settingsAt 8) i)
  | ⟨0, _⟩ => rows_q9_16
  | ⟨1, _⟩ => rows_q9_32
  | ⟨2, _⟩ => rows_q9

theorem flight_q9 : Reuse.Check grid (settingsAt 8) 8 :=
  flight_of_trace rowsQ9

#print axioms flight_q9
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
