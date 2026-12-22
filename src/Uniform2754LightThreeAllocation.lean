import Uniform2754LightThreePaid

/-! UNTESTED. An allocation is charged only for stages zero through six. No condition is imposed on its extension. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad

def allocationCheck (a : ℕ → Fin 3 → ℕ) (cap : ℕ) :=
  decide (((List.range 21).map fun j =>
    a (j/3) ⟨j%3, Nat.mod_lt _ (by decide)⟩).sum ≤ cap * 10^6)

theorem three_paid_of_allocation (base : Fin 3 → ℕ → Menu)
    (neutral : ∀ i, ∀ g, ∀ j < 4, base i 0 g j = S)
    (D : ThreeChainData base) (a : ℕ → Fin 3 → ℕ) (cap : ℕ)
    (rows : ∀ b < 7, ∀ i : Fin 3,
      rowOk (threeCharge base D b i) (billWeight 2 i.val) (stagePair b) (a b i) = true)
    (total : allocationCheck a cap = true) : BankLoad.LocalBudget 2 cap := by
  let pay := fun b i => if b < 7 then a b i else 0
  refine three_paid base neutral D pay cap ?_ ?_
  · intro b hb i
    simpa only [pay, if_pos hb] using rows b hb i
  · let entry := fun j : ℕ => pay (j/3) ⟨j%3, Nat.mod_lt _ (by decide)⟩
    change ((List.range 24).map entry).sum ≤ cap * 10^6
    have same : (List.range 21).map entry =
        (List.range 21).map (fun j => a (j/3) ⟨j%3, Nat.mod_lt _ (by decide)⟩) := by
      apply List.map_congr_left
      intro j hj
      have hj' := List.mem_range.mp hj
      exact if_pos (show j/3 < 7 by omega)
    have tail : ([21,22,23].map entry).sum = 0 := by rfl
    rw [show List.range 24 = List.range 21 ++ [21,22,23] by decide,
      List.map_append, List.sum_append, same, tail, Nat.add_zero]
    unfold allocationCheck at total
    exact of_decide_eq_true total

#print axioms three_paid_of_allocation
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
