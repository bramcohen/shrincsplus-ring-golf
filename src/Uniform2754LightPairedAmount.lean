import Uniform2754LightWeightPass
import Uniform2754LightArrivalUnits

/-! UNTESTED. Use the ticket flags for the prefix sum. Continuation checks may
reuse the arrival table with their own flag-specific weights. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost _root_.Uniform2754.LightRecordCeiling
open PhysicalSum.ChainRim.Duty.LatePair.Joint
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

def pairedAmount (u b q : ℕ) (T W : WeightTable)
    (ordinary : Window → ℕ) (wild : ℕ → ℕ) :=
  prefixAmount q ordinary wild (pairedPass u b q T W)

theorem pairedAmount_eq {u b q : ℕ} {prev : Menu} {T W : WeightTable}
    (arr : ∀ k ≤ q, arrivalSlice u b q T k = true)
    (weights : WeightValid u b q prev false false W)
    (ordinary : Window → ℕ) (wild : ℕ → ℕ) :
    pairedAmount u b q T W ordinary wild = tableAmount u b q prev T ordinary wild := by
  unfold pairedAmount tableAmount
  apply prefixAmount_congr
  intro w hw
  rw [pairedPass_eq arr weights w hw,
    tablePass_of_slices u b q T arr prev false false w hw]

end FitMenu

namespace FittedLoad

def pairedUnit (A : TicketInputs) (t : Fin 28) (b : ℕ) (i : Fin 3)
    (T W : FitMenu.WeightTable) :=
  let q := t.val+1
  let u := Event.width i
  let num := FitMenu.pairedAmount u b q T W (A.ordinary i (b-1)) (A.wild i (b-1))
  leastUnit (num, 2^192 * advanceUnit u b q (H q)) (billWeight t i.val) (stagePair b)

theorem pairedUnit_eq (A : TicketInputs) (t : Fin 28) (b : ℕ) (i : Fin 3)
    (T W : FitMenu.WeightTable) (lo : 1 ≤ b) (hi : b ≤ 6)
    (arr : ∀ k ≤ t.val+1, FitMenu.arrivalSlice (Event.width i) b (t.val+1) T k = true)
    (weights : FitMenu.WeightValid (Event.width i) b (t.val+1) (A.menus i (6-b)) false false W) :
    pairedUnit A t b i T W = (A.bill t b i.val).2 := by
  rw [← tiledUnit_eq A t b i T lo hi arr]
  simp only [pairedUnit, tiledUnit, FitMenu.pairedAmount_eq arr weights]

#print axioms pairedUnit_eq
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
