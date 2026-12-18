import KeyPrior
namespace Short2755.Primary.RootGame.AllRows.KeyPrior
open Windows RateAudit FitsCert Distinct ShrincsGolfCandidate.CodeW Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.RootInput Placement.Decode
open Offer (Frozen)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 5000

variable {K I : Type} [Fintype K] [Fintype I] (ν : Law K) (F : K → Frozen)
    (hp : 0 < ν.ev (gate F)) (w : Row) {α : Law I} {π : I → State K w}
    (h : Assemble.projects α (prior ν (Draws w)) π)

def successful := rawSuccess (ordinary ν F hp) (projects ν F hp h)

theorem projection :
    Assemble.scanMarginal
      (CountCert.scans (accepted ν F hp) (masks ν F hp) (frozen ν F hp) (ordinary ν F hp))
      w (successful ν F hp w h) (fun i => readout (frozen ν F hp) w (π i)) :=
  rawMarginal (ordinary ν F hp) (projects ν F hp h)

theorem combinedLoss (hw : w ∈ tightTable) (g : I → ℚ)
    (lo : ∀ i, 0 ≤ g i) (hi : ∀ i, g i ≤ 1) :
    α.ev g ≤ (successful ν F hp w h).ev g + (1-ν.ev (gate F) + 1/2^348) := by
  have a := loss ν F hp h g lo hi
  have b := rawLoss (ordinary ν F hp) (projects ν F hp h) hw g lo hi
  exact a.trans ((add_le_add b le_rfl).trans_eq (by unfold successful; ring))

#print axioms projection
#print axioms combinedLoss
end
end Short2755.Primary.RootGame.AllRows.KeyPrior
