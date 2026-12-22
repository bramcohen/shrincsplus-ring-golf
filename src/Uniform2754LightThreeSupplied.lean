import Uniform2754LightThreeAllocation
import Uniform2754LightMiddleStrip
import Uniform2754LightThreeRootRow

/-! UNTESTED. Each numerical premise refers only to supplied values. The allocation is independent of the stored menus. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad

structure ThreeSupplied (base tags : Fin 3 → ℕ → Menu) (hits : Fin 3 → ℕ → ℕ)
    (a : ℕ → Fin 3 → ℕ) (cap : ℕ) : Prop where
  neutral : ∀ i, ∀ g, ∀ j < 4, base i 0 g j = S
  first : ∀ i, ∀ k ≤ 3,
    windowSlice 3 k (threeStageCheck (Event.width i) (threeStored base tags i 1)) = true
  middle : ∀ i, ∀ m, 1 ≤ m → m < 5 → ∀ k ≤ 3,
    windowSlice 3 k (threeInnerRow (Event.width i) (7-(m+1))
      (threeStored base tags i (m+1)) (threeStored base tags i m)) = true
  root : ∀ i, FitMenu.checkRootCaps (Event.width i) 3 ((three base).base i 6)
    (threeStored base tags i 5) (hits i) = true
  zero : ∀ i, rootRow (Event.width i) (hits i) ((three base).base i 6) i (a 0 i) = true
  interior : ∀ i, middleStrip base tags a i = true
  six : sixChecks (a 6) = true
  total : allocationCheck a cap = true

theorem ThreeSupplied.paid {base tags : Fin 3 → ℕ → Menu} {hits : Fin 3 → ℕ → ℕ}
    {a : ℕ → Fin 3 → ℕ} {cap : ℕ} (ok : ThreeSupplied base tags hits a cap) :
    BankLoad.LocalBudget 2 cap := by
  let D := threeStoredData base tags hits ok.neutral ok.first ok.middle ok.root
  refine three_paid_of_allocation base ok.neutral D a cap ?_ ok.total
  intro b hb i
  by_cases root : b = 0
  · subst b
    exact threeCharge_zero_row base D i (a 0 i) (ok.zero i)
  by_cases last : b = 6
  · subst b
    exact sixRow_of_checks (a 6) ok.six base D i
  have lo : 1 ≤ b := by omega
  have hi : b ≤ 5 := by omega
  exact (middleCheck_iff base D b lo hi i (a b i)).mp
    ((middleStrip_iff base tags a i).mp (ok.interior i) b lo hi)

#print axioms ThreeSupplied.paid
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
