import Uniform2754LightWarmTests16
import Uniform2754LightWarmTests32
import Uniform2754LightWarmTests64

/-! UNTESTED. Tests zero to two of the warm trace setups of all three widths. -/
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


open Bands.Cohorts.ChainRim.Adjusted.Tight
open Forward.RoundedRates.Direct.Inverse.LeanBridge (binding)
open FittedLoad (Arrivals)
open _root_.Uniform2754.LightNumericBill (JointStrip TraceRows Strips)

/-- UNTESTED. Tests zero to two of the concrete trace setup of every width, by `fin_cases i` over the three widths. This leaves only the
successor stages three to five. -/
theorem warmTests (t : Fin 28) (h : 19 ≤ t.val) (i : Fin 3) (n : ℕ) (hn : n ≤ 2) :
    (traceSetup t (warmCuts t) i).test n = true := by
  fin_cases i
  · exact warmTests16 t h n hn
  · exact warmTests32 t h n hn
  · exact warmTests64 t h n hn

#print axioms warmTests
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
