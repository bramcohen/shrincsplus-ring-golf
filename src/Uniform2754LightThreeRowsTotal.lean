import Uniform2754LightThreeTotalLe

/-! UNTESTED. Row split of the load-three total bound: row seven of `threeUnits` is zero, row six is the
least unit of `threeRatioSix`, and rows below six are supplied (row five by `threeUnits_five_le`). The
conclusion is `threeTotal_le` for the combined row bound. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open _root_.Uniform2754.LightRecordCeiling
set_option autoImplicit false
noncomputable section
namespace FittedLoad

theorem threeTotal_le_rows (base : Fin 3 → ℕ → Menu)
    (neutral : ∀ i, ∀ g, ∀ j < 4, base i 0 g j = S) (R : ℕ → Fin 3 → ℕ)
    (low : ∀ b, b < 6 → ∀ i, threeUnits base b i ≤ R b i)
    (six : ∀ i, leastUnit (threeRatioSix base i) (billWeight 2 i.val) (stagePair 6) ≤ R 6 i) :
    ((three base).inputs 2).total 2 ≤
      ((List.range 24).map fun j => R (j/3) ⟨j%3, Nat.mod_lt _ (by decide)⟩).sum := by
  refine threeTotal_le base neutral R fun b hb i => ?_
  by_cases h6 : b < 6
  · exact low b h6 i
  · have : b = 6 ∨ b = 7 := by omega
    rcases this with rfl | rfl
    · unfold threeUnits
      rw [if_neg (by decide), if_pos rfl]
      exact six i
    · unfold threeUnits
      rw [if_pos rfl]
      exact Nat.zero_le _

#print axioms threeTotal_le_rows
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
