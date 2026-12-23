import Uniform2754LightThreeSeven
import Uniform2754LightThreeGroupedBill

/-! UNTESTED. The 24 row checks of the dedicated load three reduce to the rows b < 6 plus the stage-six row,
whose bill is bounded by the grouped terminal price when the neutral bases are all `S`
(`three_bill_six`); row b = 7 is zero (`three_checked_of_lt_seven`). No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

namespace FittedLoad

theorem three_checked_of_six (base3 : Fin 3 → ℕ → Menu) (rows : Fin 28 → ℕ → ℕ → ℕ)
    (neutral : ∀ i : Fin 3, ∀ g, ∀ j < 4, base3 i 0 g j = S)
    (lt : ∀ b < 6, ∀ i < 3,
      (((FittedLoad.three base3).inputs 2).bill 2 b i).2 ≤ rows 2 b i)
    (six : ∀ i : Fin 3,
      leastUnit
        (prefixAmount 3 (((FittedLoad.three base3).inputs 2).ordinary i 5)
          (((FittedLoad.three base3).inputs 2).wild i 5) (threeInterior (Event.width i)),
          2^192 * advanceUnit (Event.width i) 6 3 (H 3)) (billWeight 2 i.val) (stagePair 6)
        ≤ rows 2 6 i.val) :
    ∀ b < 8, ∀ i < 3,
      (((FittedLoad.three base3).inputs 2).bill 2 b i).2 ≤ rows 2 b i := by
  refine three_checked_of_lt_seven base3 rows ?_
  intro b hb i hi
  by_cases h : b = 6
  · subst h
    exact le_trans (three_bill_six base3 ⟨i, hi⟩ (neutral ⟨i, hi⟩)) (six ⟨i, hi⟩)
  · exact lt b (by omega) i hi

#print axioms three_checked_of_six
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
