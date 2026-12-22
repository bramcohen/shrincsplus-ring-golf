import Uniform2754ChainRimWarmMasks
import Uniform2754ChainRimWarmRough
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack












open _root_.Short2755.Primary.RootGame.Alias29.Geometry



open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Temperature (jointValid Current)

theorem sharedFormula [Fact _root_.Uniform2754.WarmReplay] (now : Current) {unit : ℕ} (hu : 0<unit) {E : LossDeck} (due : Due guide E) :
    (∑ i : Fin 26,retainedAt i) ≤
      directPrice unit (fun _ q d => PhysicalSum.ChainRim.Temperature.joint sharedRaw.expand q d) + dutyPrice E + 123/1000 :=
  (retained (Y:=fun _ _ q d => PhysicalSum.ChainRim.Temperature.joint sharedRaw.expand q d) (jointValid now sharedRaw.expand sharedReady) due).trans
    (combinedPrice hu _ E)

theorem sharedInvoice [Fact _root_.Uniform2754.WarmReplay] (now : Current) {unit : ℕ} (hu : 0<unit) {W : Plans}
    (ck : Checks W unit (fun _ q d => PhysicalSum.ChainRim.Temperature.joint sharedRaw.expand q d)) {E : LossDeck} (due : Due guide E) :
    (∑ i : Fin 26,retainedAt i) ≤
      tableCost (planRate W) * 10^6 + dutyPrice E + 123/1000 :=
  (sharedFormula now hu due).trans (add_le_add (add_le_add (planLimit hu ck) le_rfl) le_rfl)

#print axioms Adjusted.sharedInvoice
