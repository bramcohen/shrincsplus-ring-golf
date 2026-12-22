import Uniform2754LightArrivalSlices
import Uniform2754LightThreeExactStep
import Uniform2754LightThreeTickets

/-! UNTESTED. Only legal windows enter either maximum or prefix.
The same certified arrival table applies to both calculations. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3200000
namespace FitMenu

def tableStep (u b q : ℕ) (base prev : Menu) (T : Window → ℕ → ℕ → ℕ) :=
  liveFit q (1000 * advanceUnit u b q 1) base
    (fun h w => 999 * tablePass u b q prev h true w (T (firstZero w)))

def tableAmount (u b q : ℕ) (prev : Menu) (T : Window → ℕ → ℕ → ℕ)
    (ordinary : Window → ℕ) (wild : ℕ → ℕ) :=
  prefixAmount q ordinary wild (fun w => tablePass u b q prev false false w (T (firstZero w)))

theorem tableStep_eq (u b q : ℕ) (base prev : Menu) (T : Window → ℕ → ℕ → ℕ)
    (ok : ∀ k ≤ q, arrivalSlice u b q T k = true) :
    tableStep u b q base prev T = advanceMenu u b q base prev := by
  rw [tableStep, liveFit_eq, advanceMenu]
  apply fit_eq_on_domain
  intro h w hw
  rw [tablePass_of_slices u b q T ok prev h true w hw, sparsePass_stage]

theorem tableAmount_eq (u b q : ℕ) (prev : Menu) (T : Window → ℕ → ℕ → ℕ)
    (ok : ∀ k ≤ q, arrivalSlice u b q T k = true)
    (ordinary : Window → ℕ) (wild : ℕ → ℕ) :
    tableAmount u b q prev T ordinary wild =
      prefixAmount q ordinary wild (ticketPrice u b q prev) := by
  unfold tableAmount
  apply prefixAmount_congr
  intro w hw
  rw [tablePass_of_slices u b q T ok prev false false w hw, sparsePass_ticket]

#print axioms tableStep_eq
#print axioms tableAmount_eq
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
