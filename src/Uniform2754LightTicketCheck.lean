import Uniform2754LightDemandUpper
import Uniform2754LightPartialDemand

/-! UNTESTED. A dense ticket checks each projected key once. A sparse
ticket can instead check just the charged lanes, exactly or from above. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad

def TicketCheck (A : TicketInputs) (t : Fin 28) (b : ℕ) (i : Fin 3)
    (T W : FitMenu.WeightTable) : Prop :=
  FitMenu.MarkedWeights (Event.width i) b (t.val+1) (A.menus i (6-b)) W ∨
  (∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k, FitMenu.demandTile (Event.width i) b (t.val+1)
    (A.menus i (6-b)) T W (A.ordinary i (b-1)) (A.wild i (b-1)) k x = true) ∨
  (∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k,
    windowTile (t.val+1) k x (upperDemand A t b i T W) = true)

theorem TicketCheck.bound {A : TicketInputs} {t : Fin 28} {b : ℕ} {i : Fin 3}
    {T W : FitMenu.WeightTable} (ok : TicketCheck A t b i T W) :
    AmountBound A t b i T W := by
  rcases ok with full | live | upper
  · exact (full.partialAmount (T := T) (A.ordinary i (b-1)) (A.wild i (b-1))).symm.le
  · exact (FitMenu.pairedAmount_of_partialDemandTiles _ _ live).symm.le
  · exact amount_of_upperDemand upper

#print axioms TicketCheck.bound
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
