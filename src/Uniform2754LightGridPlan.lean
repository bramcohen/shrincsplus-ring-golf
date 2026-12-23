import Uniform2754LightPackedAssembly
import Uniform2754ChainWarmProofTraceEndTotal
import Uniform2754ChainWarmProofTraceCube16B8
import Uniform2754ChainWarmProofTraceReady

/-! UNTESTED. The validated grid and terminal cube supply the
invoice acceptance proof for every choice of width policy. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid validated)
open PhysicalSum.ChainRim.Temperature (Current)
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

namespace BankLoad

def gridValues : GridInvoice.Values := GridInvoice.bill grid WarmCore.Cube16B8.data

theorem gridAccepted (K : GridInvoice.WidthPolicy) :
    GridInvoice.Accepted grid K gridValues :=
  GridInvoice.permitted validated WarmCore.Cube16B8.valid K

def PackedPlan.ofGrid
    {X : Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Quote}
    {p : Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Prices X}
    (now : Current) (K : GridInvoice.WidthPolicy)
    (cuts : Thresholds) (flight : ∀ t : Fin 28, 19 ≤ t.val → Reuse.Check grid cuts t)
    (depth : ℕ) (base : Fin 28 → Fin 3 → ℕ → Menu)
    (room : GridInvoice.charge grid K gridValues +
      (FittedLoad.pooledCeiling (mixedLoads cuts depth base) : ℚ) / 10^9 ≤ p.warm + p.terminal) :
    PackedPlan p :=
  ⟨now, K, gridValues, gridAccepted K, cuts, flight, depth, base, room⟩

#print axioms gridAccepted
#print axioms PackedPlan.ofGrid
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
