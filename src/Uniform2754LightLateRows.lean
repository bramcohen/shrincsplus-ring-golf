import Uniform2754LightTraceStrip
import Uniform2754LightTraceTests
import Uniform2754LightTraceSaved

/-! UNTESTED. Trace rows for any load, in the two ways that need no stream table. `rowsOfCheck`: from `Reuse.Check grid cuts t`
(and `3 <= t+1`) via `TraceRows.ofTests`, with no cache. `rowsOfSaved`: from a validated stream setup `z` equal to
`traceSetup t cuts i` (same width, load, thresholds and cubes) and its saved states `h0 .. h6`, via `TraceRows.ofSeven`.
Meant for the loads 20 to 28. No `sorry`. -/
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
open WarmCore.Intake WarmCore.Intake.Light

theorem check_test {t : Fin 28} {cuts : Thresholds} (c : Reuse.Check grid cuts t) (h : 3 ≤ t.val+1) (i : Fin 3) :
    ∀ j, j < 6 → (traceSetup t cuts i).test j = true :=
  fun j hj => List.all_eq_true.mp (c h i) j (List.mem_range.mpr hj)

def rowsOfCheck {t : Fin 28} {cuts : Thresholds} (c : Reuse.Check grid cuts t) (h : 3 ≤ t.val+1)
    (i : Fin 3) : TraceRows (traceSetup t cuts i) :=
  TraceRows.ofTests _ (check_test c h i)

def rowsOfSaved {t : Fin 28} {cuts : Thresholds} {i : Fin 3} {z : Setup}
    (e : traceSetup t cuts i = z) {w0 w1 w2 w3 w4 w5 w6 : Occupancy}
    {d0 d1 d2 d3 d4 d5 d6 : Nat → Nat}
    (h0 : Stream.Saved z 0 w0 d0) (h1 : Stream.Saved z 1 w1 d1) (h2 : Stream.Saved z 2 w2 d2)
    (h3 : Stream.Saved z 3 w3 d3) (h4 : Stream.Saved z 4 w4 d4) (h5 : Stream.Saved z 5 w5 d5)
    (h6 : Stream.Saved z 6 w6 d6) : TraceRows (traceSetup t cuts i) := by
  rw [e]
  exact TraceRows.ofSeven w0 w1 w2 w3 w4 w5 w6 d0 d1 d2 d3 d4 d5 d6 h0 h1 h2 h3 h4 h5 h6

theorem rowsOfCheck_ordinary {t : Fin 28} {cuts : Thresholds} (c : Reuse.Check grid cuts t) (h : 3 ≤ t.val+1)
    (i : Fin 3) (k b x : ℕ) :
    (rowsOfCheck c h i).ordinary k b x = (traceSetup t cuts i).state (b-1) k x :=
  (rowsOfCheck c h i).ordinary_eq k b x

#print axioms rowsOfCheck_ordinary
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
