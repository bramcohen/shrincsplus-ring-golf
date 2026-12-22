import Uniform2754ChainPhysicalInvoiceBatched
import Uniform2754ChainWarmProofAfterNine
import Uniform2754ChainWarmProofTraceLagHornerAnyQ10Load
import Uniform2754ChainWarmProofTraceLagHornerAnyQ11Load
import Uniform2754ChainWarmProofTraceLagHornerAnyQ12Load
import Uniform2754ChainWarmProofTraceLagHornerAnyQ13Load
import Uniform2754ChainWarmProofTraceLagHornerAnyQ14Load
import Uniform2754ChainWarmProofTraceLagHornerAnyQ15Load
import Uniform2754ChainWarmProofTraceLagHornerAnyQ16Load
import Uniform2754ChainWarmProofTraceLagHornerAnyQ17Load
import Uniform2754ChainWarmProofTraceLagHornerAnyQ18Load
import Uniform2754ChainWarmProofTraceLagHornerAnyQ19Load
import Uniform2754ChainWarmProofTraceLagHornerAnyQ20Load
import Uniform2754ChainWarmProofTraceLagHornerAnyQ21Load
import Uniform2754ChainWarmProofTraceLagHornerAnyQ22Load
import Uniform2754ChainWarmProofTraceLagHornerAnyQ23Load
import Uniform2754ChainWarmProofTraceLagHornerAnyQ24Load
import Uniform2754ChainWarmProofTraceLagHornerAnyQ25Load
import Uniform2754ChainWarmProofTraceLagHornerAnyQ26Load
import Uniform2754ChainWarmProofTraceLagHornerAnyQ27Load
import Uniform2754ChainWarmProofTraceLagHornerAnyQ28Load
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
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

set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536
open Wide.History2754.Draws


namespace Bulk.WarmTail

open Forward.RoundedRates.Direct.Inverse.Frames.AnyLoad.Small

theorem allRemaining (i : Fin 28) (hi : 9 ≤ i.val) :
    Tight.Witness (2^500) i (proposal i) := by
  fin_cases i
  · exact absurd hi (by decide +kernel)
  · exact absurd hi (by decide +kernel)
  · exact absurd hi (by decide +kernel)
  · exact absurd hi (by decide +kernel)
  · exact absurd hi (by decide +kernel)
  · exact absurd hi (by decide +kernel)
  · exact absurd hi (by decide +kernel)
  · exact absurd hi (by decide +kernel)
  · exact absurd hi (by decide +kernel)
  · exact L10.load10
  · exact L11.load11
  · exact L12.load12
  · exact L13.load13
  · exact L14.load14
  · exact L15.load15
  · exact L16.load16
  · exact L17.load17
  · exact L18.load18
  · exact L19.load19
  · exact L20.load20
  · exact L21.load21
  · exact L22.load22
  · exact L23.load23
  · exact L24.load24
  · exact L25.load25
  · exact L26.load26
  · exact L27.load27
  · exact L28.load28

open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
  (batchedTargets)

theorem warmRetained (replay : _root_.Uniform2754.WarmReplay) (now : Current)
    {E : LossDeck} (due : Due guide E) :
    (∑ i : Fin 26, retainedAt i) ≤ batchedTargets.warm + dutyPrice E + 123/1000 := by
  let : Fact _root_.Uniform2754.WarmReplay := ⟨replay⟩
  exact close afterNine now due allRemaining

/-- Remove the separately priced terminal and layer-zero charges. -/
theorem warmNet (replay : _root_.Uniform2754.WarmReplay) (now : Current)
    {E : LossDeck} (due : Due guide E) :
    (∑ i : Fin 26, retainedAt i) - 123/1000 - dutyPrice E ≤ batchedTargets.warm := by
  rw [sub_le_iff_le_add, sub_le_iff_le_add]
  exact warmRetained replay now due

/-- The retained line of the batched physical invoice. -/
theorem batchedRetained (replay : _root_.Uniform2754.WarmReplay) (now : Current)
    {E : LossDeck} (due : Due guide E) (terminal : dutyPrice E ≤ batchedTargets.terminal) :
    (∑ i : Fin 26, retainedAt i) ≤ batchedTargets.warm + batchedTargets.terminal + 123/1000 :=
  (warmRetained replay now due).trans (add_le_add (add_le_add le_rfl terminal) le_rfl)

#print axioms warmRetained
#print axioms warmNet
#print axioms batchedRetained
