import Uniform2754ChainRadiusProofJointBatched22
namespace RadiusMini.Trial
set_option maxHeartbeats 280000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 320000

def block (p : Nat) := ∀ d : Fin 7, d.val + p ≤ 6 → invoice p (d.val+2)
theorem batched0 : block 0 := by unfold block invoice; decide +kernel
theorem batched1 : block 1 := by unfold block invoice; decide +kernel
theorem batched2 : block 2 := by unfold block invoice; decide +kernel
theorem batched3 : block 3 := by unfold block invoice; decide +kernel
theorem batched4 : block 4 := by unfold block invoice; decide +kernel
theorem batched5 : block 5 := by unfold block invoice; decide +kernel
theorem batched6 : block 6 := by unfold block invoice; decide +kernel

theorem batchAll : ∀ p ≤ 6, ∀ D, 2 ≤ D → D ≤ 8-p → invoice p D := by
  intro p hp D lo hi
  have f : block p := by
    obtain rfl|rfl|rfl|rfl|rfl|rfl|rfl : p=0 ∨ p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 := by omega
    exact batched0
    exact batched1
    exact batched2
    exact batched3
    exact batched4
    exact batched5
    exact batched6
  have a := f ⟨D-2,by omega⟩ (by dsimp;omega)
  dsimp only at a
  rw [Nat.sub_add_cancel lo] at a
  exact a
#print axioms batchAll
end RadiusMini.Trial
