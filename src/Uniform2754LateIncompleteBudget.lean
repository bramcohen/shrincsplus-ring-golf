import Uniform2754LateIncompleteDates
import Uniform2753SideBudget

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
open Finset PooledRows Ordered.Census
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.SheetMass
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000

/-- Aggregate the gap charges using the exact prices of the two checked sides. -/
theorem incompleteDay (j : Fin 44) (lo : 32 ≤ j.val) (hi : j.val < 34)
    (A : ℚ) (nn : 0 ≤ A)
    (ok : ∀ g ∈ Icc 1 28, Covered j.val g (simplePrice A g)) :
    (∑ x ∈ upperCells, incomplete j x.1 x.2) ≤ A * SideBudget.limit := by
  refine (openSum j lo hi).trans ?_
  refine le_trans ?_ (SideBudget.collapse A nn Sides.cost Sides.cost_eq)
  refine sum_le_sum fun g hg => ?_
  obtain ⟨s,eq⟩ := Sides.sides g hg
  rw [eq]
  exact pooledOpen lo hi (mem_Icc.mp hg).1 (mem_Icc.mp hg).2 s (ok g hg)

def openCap (j : ℕ) : ℚ :=
  if j = 32 then 17845658294766164182863 else 3377831883234823697443

theorem incompleteBudget
    (ok : ∀ j ∈ ({32,33} : Finset ℕ), ∀ g ∈ Icc 1 28,
      Covered j g (simplePrice (openCap j) g)) :
    pooled incomplete ≤ (384789314 : ℚ) := by
  rw [incompleteUpper]
  refine le_trans (add_le_add
    (incompleteDay 32 (by decide) (by decide) (openCap 32) (by decide +kernel) (ok 32 (by decide)))
    (incompleteDay 33 (by decide) (by decide) (openCap 33) (by decide +kernel) (ok 33 (by decide)))) ?_
  decide +kernel

#print axioms incompleteBudget
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
