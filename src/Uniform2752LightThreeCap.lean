import Uniform2752LightThreeUnits
import Uniform2754LightRowPlanBridge

/-! UNTESTED. The four menu conditions suffice for a load-three certificate at its computed ceiling. -/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad


def storedCap (base tags : Fin 3 → ℕ → Menu) (hits : Fin 3 → ℕ → ℕ) :=
  _root_.Uniform2754.LightRowPlan.cap 3 (storedUnits base tags hits)

structure StoredChecks (base tags : Fin 3 → ℕ → Menu) (hits : Fin 3 → ℕ → ℕ) : Prop where
  neutral : ∀ i, ∀ g, ∀ j < 4, base i 0 g j = S
  first : ∀ i, ∀ k ≤ 3,
    windowSlice 3 k (threeStageCheck (Event.width i) (threeStored base tags i 1)) = true
  middle : ∀ i, ∀ m, 1 ≤ m → m < 5 → ∀ k ≤ 3,
    windowSlice 3 k (threeInnerRow (Event.width i) (7-(m+1))
      (threeStored base tags i (m+1)) (threeStored base tags i m)) = true
  root : ∀ i, FitMenu.checkRootCaps (Event.width i) 3 ((three base).base i 6)
    (threeStored base tags i 5) (hits i) = true

theorem StoredChecks.supplied {base tags : Fin 3 → ℕ → Menu} {hits : Fin 3 → ℕ → ℕ}
    (ok : StoredChecks base tags hits) :
    ThreeSupplied base tags hits (storedUnits base tags hits) (storedCap base tags hits) := by
  obtain ⟨zero, middle, last⟩ := storedRows base tags hits
  exact ⟨ok.neutral, ok.first, ok.middle, ok.root, zero, middle, last,
    (BankLoad.allocation_three_min _ _).mpr le_rfl⟩

#print axioms StoredChecks.supplied
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
