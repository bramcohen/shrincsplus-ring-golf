import Uniform2754LightSelectedStrip
import Uniform2754LightTraceStrip

/-! UNTESTED. The wild field of the selected strip equals `Setup.old` of the trace setup. -/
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


open FittedLoad (Arrivals)
open _root_.Uniform2754.LightNumericBill (TraceRows Strips JointStrip)

/-- UNTESTED. The wild field of the selected strip at late loads is the `Setup.old` of the trace setup, through `TraceRows.wild_eq`: for every stage `b` the
count is `old (b-1) k`. -/
theorem selectedStrip_wild_eq {data : Fin 28 → TileData} (late : LateRows data)
    (t : Fin 28) (lo : 3 ≤ t.val) (base : Fin 3 → ℕ → Menu)
    (T : Arrivals) (S : Stock) (i : Fin 3) (k b : ℕ) :
    (selectedStrip late t lo base T S i k).wild b =
      (traceSetup t ((data t).load t base).cuts i).old (b-1) k :=
  (selectedRows late t lo base i).wild_eq k b

#print axioms selectedStrip_wild_eq
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
