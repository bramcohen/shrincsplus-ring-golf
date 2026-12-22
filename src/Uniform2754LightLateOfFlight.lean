import Uniform2754LightSelectedStrip
import Uniform2754LightLateRows

/-! UNTESTED. The loads from 19 up have no public stream, but `terminal_of_strips` already carries the flight check
`Reuse.Check grid (data t).cuts t` for them. `lateOfFlight` turns that premise into the `LateRows data` that `selectedRows`
asks for, with no cache (`rowsOfCheck`). No `sorry`. -/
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

def lateOfFlight {data : Fin 28 → TileData}
    (flight : ∀ t : Fin 28, 19 ≤ t.val → Reuse.Check grid (data t).cuts t) : LateRows data :=
  fun t h i => rowsOfCheck (flight t h) (by omega) i

theorem lateOfFlight_ordinary {data : Fin 28 → TileData}
    (flight : ∀ t : Fin 28, 19 ≤ t.val → Reuse.Check grid (data t).cuts t)
    (t : Fin 28) (h : 19 ≤ t.val) (i : Fin 3) (k b x : ℕ) :
    (lateOfFlight flight t h i).ordinary k b x = (traceSetup t (data t).cuts i).state (b-1) k x :=
  rowsOfCheck_ordinary (flight t h) (by omega) i k b x

#print axioms lateOfFlight_ordinary
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
