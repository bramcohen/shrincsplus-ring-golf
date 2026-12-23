import Uniform2754LightFittedThree

/-! UNTESTED. Load three needs no check at stage seven.
The first source of `FittedLoad.three` is zero, so `TicketInputs.bill_seven_zero` makes the row b = 7 of its
bill zero. Hence the 24 row checks of the dedicated load three reduce to the 21 rows b < 7. This is the shape of
the `three` premise of `mixed_checked_of_mirrors`. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section

namespace FittedLoad

theorem three_checked_of_lt_seven (base3 : Fin 3 → ℕ → Menu) (rows : Fin 28 → ℕ → ℕ → ℕ)
    (lt : ∀ b < 7, ∀ i < 3,
      (((FittedLoad.three base3).inputs 2).bill 2 b i).2 ≤ rows 2 b i) :
    ∀ b < 8, ∀ i < 3,
      (((FittedLoad.three base3).inputs 2).bill 2 b i).2 ≤ rows 2 b i := by
  intro b hb i hi
  by_cases h : b = 7
  · subst h
    have zero := TicketInputs.bill_seven_zero ((FittedLoad.three base3).inputs 2) 2 ⟨i, hi⟩ rfl
    exact le_of_eq_of_le zero (Nat.zero_le _)
  · exact lt b (by omega) i hi

#print axioms three_checked_of_lt_seven
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
