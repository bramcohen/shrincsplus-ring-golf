import Uniform2754ChainRimForecast
import Uniform2754ChainRimSweep
import Mathlib.Algebra.Polynomial.Degree.Lemmas
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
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
open PhysicalSum.ChainRim (guide)


def Checks (W : Plans) (unit : ℕ) (Y : Tables) :=
  Verified W (lanes shelf unit) (finalLane HistU16B8N1.catalogue unit) Y

theorem planLimit {unit : ℕ} (hu : 0 < unit) {W : Plans} {Y : Tables} (ck : Checks W unit Y) :
    directPrice unit Y ≤ tableCost (planRate W) * 10^6 :=
  mul_le_mul_of_nonneg_right (priceByPlan (ledger allRanks HistU16B8N1.checked hu) ck) (by norm_num)

theorem planInvoice [Fact _root_.Uniform2754.WarmReplay] {unit : ℕ} (hu : 0 < unit) {W : Plans} {L : Library} (ready : L.Ready)
    (ck : Checks W unit (fun _ q d => L.word q d)) {E : LossDeck} (due : Due guide E) :
    (∑ i : Fin 26,retainedAt i) ≤
      tableCost (planRate W) * 10^6 + dutyPrice E + 123/1000 :=
  (packedPrice L ready hu due).trans (add_le_add (add_le_add (planLimit hu ck) le_rfl) le_rfl)

theorem exactInvoice [Fact _root_.Uniform2754.WarmReplay] {unit : ℕ} (hu : 0 < unit) {W : Plans}
    (ck : Checks W unit (fun _ q d => directWord q d)) {E : LossDeck} (due : Due guide E) :
    (∑ i : Fin 26,retainedAt i) ≤
      tableCost (planRate W) * 10^6 + dutyPrice E + 123/1000 :=
  (exactPrice hu due).trans (add_le_add (add_le_add (planLimit hu ck) le_rfl) le_rfl)

#print axioms planInvoice

