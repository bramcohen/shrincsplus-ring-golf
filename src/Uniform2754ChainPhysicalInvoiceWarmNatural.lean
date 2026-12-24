import Uniform2754ChainPhysicalInvoiceWarmRetained
import Uniform2754ChainPhysicalInvoiceFit
import Uniform2754ChainRadiusProofJointShiftLightJoined
set_option autoImplicit false

/- `Inputs warmTargets` on the natural deck `naturalDeck gridUnit`: `Due` is `naturalChecked`, and the
retained input comes from `joinedPaid`. Remaining hypotheses, exactly as `joinedPaid` states them:
an accepted grid invoice `Accepted grid K Y` whose charge is at most the warm price, a vector `δ` with
`joined t ≤ fiveReference t + δ t` for every load t, and `∑ δ ≤ 4114198599/10^9`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
open PhysicalSum.ChainRim.PackedRow
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
  (warmTargets Inputs totalCost tripleRows otherRows gapRows Edge)

theorem warmRetainedNatural {K : Reuse.GridInvoice.WidthPolicy} {Y : Reuse.GridInvoice.Values}
    (good : Reuse.GridInvoice.Accepted grid K Y)
    (price : Reuse.GridInvoice.charge grid K Y ≤ warmTargets.warm)
    (δ : Fin 28 → ℚ)
    (verified : ∀ t, Reuse.Later.joined t ≤ Reuse.fiveReference t + δ t)
    (net : (∑ t, δ t) ≤ 4114198599 / 10^9) :
    (∑ i : Fin 26, retainedAt i) ≤ warmTargets.warm + warmTargets.terminal + 123/1000 := by
  have h := Reuse.Later.joinedPaid Temperature.selected good δ verified net
  have t : warmTargets.terminal = target := by
    simp [warmTargets, Prices.targets, target]
  rw [t]
  linarith only [h, price]

theorem warmInputsNatural
    (three : totalCost tripleRows ≤ warmTargets.three)
    (complete : totalCost otherRows ≤ warmTargets.complete)
    (incomplete : totalCost gapRows ≤ warmTargets.gap)
    (late : Edge.late * 10^6 ≤ warmTargets.late)
    {K : Reuse.GridInvoice.WidthPolicy} {Y : Reuse.GridInvoice.Values}
    (good : Reuse.GridInvoice.Accepted grid K Y)
    (price : Reuse.GridInvoice.charge grid K Y ≤ warmTargets.warm)
    (δ : Fin 28 → ℚ)
    (verified : ∀ t, Reuse.Later.joined t ≤ Reuse.fiveReference t + δ t)
    (net : (∑ t, δ t) ≤ 4114198599 / 10^9) :
    Inputs warmTargets :=
  ⟨three, complete, incomplete, late, warmRetainedNatural good price δ verified net⟩

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
