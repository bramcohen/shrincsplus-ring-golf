import Uniform2752WalkGuardCube16B1
import Uniform2754ChainWarmProofTraceCube32B1
import Uniform2754ChainWarmProofTraceCube64B1
import Uniform2754ChainWarmProofTraceCube16B7

/-! Statement and proofs; built by the lead before landing.

WalkGuard, inequality (2) of the note Uniform2754WorkerThreeWalkGuard §1 for the other three cubes
(width 32 block one, width 64 block one, width 16 block seven), as in `cube16B1`: every `k ≤ 28`
satisfies `cubeSum A k ≤ 2^500`, checked as a Bool statement over `List.range 29` by
`decide +kernel`. `cubesAll` collects the four cubes. -/
namespace WarmCore.Intake.Light
open Token
set_option exponentiation.threshold 65536
set_option maxRecDepth 32000

theorem cube32B1All :
    (List.range 29).all (fun k => decide (CubeAt WarmCore.Cube32B1.data k)) = true := by
  decide +kernel

theorem cube64B1All :
    (List.range 29).all (fun k => decide (CubeAt WarmCore.Cube64B1.data k)) = true := by
  decide +kernel

theorem cube16B7All :
    (List.range 29).all (fun k => decide (CubeAt WarmCore.Cube16B7.data k)) = true := by
  decide +kernel

theorem cube32B1 : ∀ k, k ≤ 28 → CubeAt WarmCore.Cube32B1.data k := by
  intro k hk
  have h := List.all_eq_true.mp cube32B1All k (List.mem_range.mpr (by omega))
  exact of_decide_eq_true h

theorem cube64B1 : ∀ k, k ≤ 28 → CubeAt WarmCore.Cube64B1.data k := by
  intro k hk
  have h := List.all_eq_true.mp cube64B1All k (List.mem_range.mpr (by omega))
  exact of_decide_eq_true h

theorem cube16B7 : ∀ k, k ≤ 28 → CubeAt WarmCore.Cube16B7.data k := by
  intro k hk
  have h := List.all_eq_true.mp cube16B7All k (List.mem_range.mpr (by omega))
  exact of_decide_eq_true h

/-- The 116 inequalities (2): the four cubes at every input count `k ≤ 28`. -/
theorem cubesAll : ∀ k, k ≤ 28 →
    CubeAt WarmCore.Cube16B1.data k ∧ CubeAt WarmCore.Cube32B1.data k ∧
    CubeAt WarmCore.Cube64B1.data k ∧ CubeAt WarmCore.Cube16B7.data k :=
  fun k hk => ⟨cube16B1 k hk, cube32B1 k hk, cube64B1 k hk, cube16B7 k hk⟩

#print axioms cube32B1
#print axioms cube64B1
#print axioms cube16B7
#print axioms cubesAll
end WarmCore.Intake.Light
