import Uniform2752LightCacheTerminal
import Uniform2754LightRateNone

/-! UNTESTED (never built; no toolchain). Port of the 2,753 module `Uniform2754LightSharedNone` (copied unchanged: it contains no allowance numeral and calls no allowance-bearing theorem; only the imports point at the 2,752 ports). Original note: UNTESTED. With the empty cache the shared rates, and the shared arrivals built from them, do not depend on the supplied
`PositiveData`: any `X` gives the same value. So a terminal run with `rates := noKeep` needs no rate data at all. No `sorry`. -/
set_option autoImplicit false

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

open FittedLoad (Arrivals KeepRate PositiveData rateTest compactArrivals positiveData rateData
  TenStripes sharedArrivals)


theorem sharedRates_noKeep (X Y : PositiveData) :
    sharedRates FittedLoad.noKeep X = sharedRates FittedLoad.noKeep Y := by
  unfold sharedRates
  rw [FittedLoad.rateData_noKeep X Y]

theorem sharedArrivals_noKeep (top t : Fin 28) (X Y : PositiveData) :
    sharedArrivals top t (sharedRates FittedLoad.noKeep X) =
      sharedArrivals top t (sharedRates FittedLoad.noKeep Y) := by
  rw [sharedRates_noKeep X Y]

#print axioms sharedArrivals_noKeep
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
