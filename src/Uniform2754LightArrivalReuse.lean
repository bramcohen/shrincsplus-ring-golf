import Uniform2754LightTicketRatio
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

/-- Index m prices ticket 6-m and creates menu m+1. An already proved
menu identity suffices, regardless of how that menu was obtained. -/
theorem tablePair (u q : ℕ) (base : ℕ → Menu) (L : Bool → Window → ℕ)
    (m : ℕ) (hm : m < 6) (prev : Menu) (saved : prev = chain u q base L m)
    (T : Window → ℕ → ℕ → ℕ) (ok : ∀ k ≤ q, arrivalSlice u (6-m) q T k = true)
    (first : Window → ℕ) (ordinary : ℕ → Window → ℕ) (wild : ℕ → ℕ → ℕ) :
    ticketRatio u q first (chain u q base L) ordinary wild (6-m) =
      (tableAmount u (6-m) q prev T (ordinary (5-m)) (wild (5-m)),
        2^192 * advanceUnit u (6-m) q (H q)) ∧
    tableStep u (6-m) q (base (m+1)) prev T = chain u q base L (m+1) := by
  constructor
  · rw [tableAmount_eq u (6-m) q prev T ok, saved, ticketRatio,
      if_neg (show 6-m ≠ 7 by omega), if_neg (show 6-m ≠ 0 by omega),
      show 6-(6-m)=m by omega, show 6-m-1=5-m by omega]
  · rw [tableStep_eq u (6-m) q _ prev T ok, saved, show 6-m=7-(m+1) by omega]
    exact advanceMenu_eq u q m base L

#print axioms tablePair
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
