import Uniform2754LightThreeLocalBudget
import Uniform2754LightThreeCost

/-! UNTESTED. The owner data for load three as one structure. `ThreeChainData` holds the stored chain per width
(`r`, `hits`) with its `zero`, `same`, interior `steps` (stages 5 down to 1) and the root cap check; stage six
(the first step from `groupMenu Lcap`) is supplied as window rows and discharged by `stage_six_three`.
`three_localBudget_of_data` turns the data plus the numeric bound into `BankLoad.LocalBudget 2 cap`. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

namespace FittedLoad

structure ThreeChainData (base : Fin 3 → ℕ → Menu) where
  r : Fin 3 → ℕ → Menu
  hits : Fin 3 → ℕ → ℕ
  zero : ∀ i, r i 0 = groupMenu Lcap
  same : ∀ i, ∀ m ≤ 6, ∀ g, ∀ j < 4, r i m g j = ((three base).base i) m g j
  rowsSix : ∀ i, ∀ k ≤ 3, windowSlice 3 k (threeStageCheck (Event.width i) (r i 1)) = true
  inner : ∀ i, ∀ m, 1 ≤ m → m < 6 → Stage (Event.width i) (7-(m+1)) 3 (r i (m+1)) (r i m)
  checked : ∀ i, FitMenu.checkRootCaps (Event.width i) 3 (((three base).base i) 6) (r i 5) (hits i) = true

theorem ThreeChainData.steps {base : Fin 3 → ℕ → Menu} (D : ThreeChainData base) :
    ∀ i, ∀ m < 6, Stage (Event.width i) (7-(m+1)) 3 (D.r i (m+1)) (D.r i m) := by
  intro i m hm
  rcases Nat.eq_zero_or_pos m with rfl | pos
  · rw [D.zero i]
    exact stage_six_three (Event.width i) (D.r i 1) (D.rowsSix i)
  · exact D.inner i m pos hm

theorem three_localBudget_of_data (base : Fin 3 → ℕ → Menu)
    (neutral : ∀ i, ∀ g, ∀ j < 4, base i 0 g j = S) (D : ThreeChainData base) (cap : ℕ)
    (small : ((List.range 24).map fun j =>
        chainRowBound base D.r
          (fun i => leastUnit
            (ticketRoot (Event.width i) 3 (rootMenu (((three base).base i) 6) (D.hits i)),
              (Event.width i)^3 * advanceUnit (Event.width i) 0 3 (H 3)) (billWeight 2 i.val) (stagePair 0))
          (fun i => leastUnit (threeRatioSix base i) (billWeight 2 i.val) (stagePair 6))
          (j/3) ⟨j%3, Nat.mod_lt _ (by decide)⟩).sum ≤ cap * 10^6) :
    BankLoad.LocalBudget 2 cap :=
  three_localBudget_of_closed base neutral D.r D.hits D.zero D.same D.steps D.checked cap small

#print axioms ThreeChainData.steps
#print axioms three_localBudget_of_data
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
