import Uniform2754LightPackedRoute
import Uniform2754ChainPhysicalInvoiceSplit

/-! UNTESTED. End-to-end skeleton for the low-load physical bound.

`Physical.packed_route_physicalLow` concludes `smallBill deepRate ≤ p.total / 10^6`, the conclusion of
`Physical.physicalLow`, from the five fields of `Physical.Inputs` taken as hypotheses named after the fields.
The field `retained` is not a hypothesis: it is discharged by the packed route, from a `PackedPlan`
(the grid invoice, thresholds, packed depth and bases, and the room inequality of `packed_route_retained`).

Map of the open obligations (field: where it is proved, if anywhere). Entries marked candidate are unchecked.
  three       totalCost tripleRows <= p.three         open on this branch; candidate owner: none found yet
  complete    totalCost otherRows <= p.complete       open on this branch; candidate owner: none found yet
  incomplete  totalCost gapRows <= p.gap              candidate: IncompleteD1PaidBill
  late        Edge.late * 10^6 <= p.late              candidate: ChainPrefixProofUnconditional.allNumerical
  retained    sum of retainedAt <= warm+terminal+123/1000   proved here via BankLoad.packed_route_retained
`Physical.fit` takes this bound to the ledger with the deep, cap and pool hypotheses; it lives in
`ChainPhysicalInvoiceFit`, which is not imported here. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)
open PhysicalSum.ChainRim.Temperature (Current)
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section

namespace BankLoad

/-- Everything the packed route needs besides the price record itself. -/
structure PackedPlan
    {X : Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Quote}
    (p : Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Prices X) where
  now : Current
  K : GridInvoice.WidthPolicy
  Y : GridInvoice.Values
  good : GridInvoice.Accepted grid K Y
  cuts : Thresholds
  flight : ∀ t : Fin 28, 19 ≤ t.val → Reuse.Check grid cuts t
  depth : ℕ
  base : Fin 28 → Fin 3 → ℕ → Menu
  room : GridInvoice.charge grid K Y +
    (FittedLoad.pooledCeiling (mixedLoads cuts depth base) : ℚ) / 10^9 ≤ p.warm + p.terminal

theorem PackedPlan.retained
    {X : Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Quote}
    {p : Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Prices X}
    (plan : PackedPlan p) :
    (∑ i : Fin 26, retainedAt i) ≤ p.warm + p.terminal + 123/1000 :=
  packed_route_retained p plan.now plan.good plan.cuts plan.flight plan.depth plan.base plan.room

end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open Finset Contacts Batch
open scoped Classical
noncomputable section

theorem packed_route_physicalLow (p : Prices exactRows)
    (three : totalCost tripleRows ≤ p.three)
    (complete : totalCost otherRows ≤ p.complete)
    (incomplete : totalCost gapRows ≤ p.gap)
    (late : Edge.late * 10^6 ≤ p.late)
    (plan : Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources.BankLoad.PackedPlan p) :
    smallBill deepRate ≤ p.total / 10^6 :=
  physicalLow p three complete incomplete late plan.retained

#print axioms packed_route_physicalLow
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
