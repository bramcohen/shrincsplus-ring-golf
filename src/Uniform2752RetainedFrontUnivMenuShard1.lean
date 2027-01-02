import Uniform2752RetainedFrontUnivMenuCol7
import Uniform2752RetainedFrontUnivMenuCol8
import Uniform2752RetainedFrontUnivMenuCol9
import Uniform2752RetainedFrontUnivMenuCol10
import Uniform2752RetainedFrontUnivMenuCol11
import Uniform2752RetainedFrontUnivMenuCol12
import Uniform2752RetainedFrontUnivMenuCol13

/-! `C5+.1b` universal `q`-independent menu shard `1` (columns `7..13`). -/
namespace Uniform2752RetainedFrontUniversalMenus
open Uniform2752RetainedFrontMenuBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

noncomputable def univMenuShard1 : List (List (List UnivRow)) :=
  [univMenuCol7,
    univMenuCol8,
    univMenuCol9,
    univMenuCol10,
    univMenuCol11,
    univMenuCol12,
    univMenuCol13]

theorem univMenuShard1_eq :
    computeUnivShard 7 7 = univMenuShard1 := by
  unfold computeUnivShard univMenuShard1
  change [computeUnivCol candidates 7,
    computeUnivCol candidates 8,
    computeUnivCol candidates 9,
    computeUnivCol candidates 10,
    computeUnivCol candidates 11,
    computeUnivCol candidates 12,
    computeUnivCol candidates 13] =
    [univMenuCol7,
      univMenuCol8,
      univMenuCol9,
      univMenuCol10,
      univMenuCol11,
      univMenuCol12,
      univMenuCol13]
  simp only [univMenuCol7_eq,
    univMenuCol8_eq,
    univMenuCol9_eq,
    univMenuCol10_eq,
    univMenuCol11_eq,
    univMenuCol12_eq,
    univMenuCol13_eq]

#print axioms univMenuShard1_eq
end Uniform2752RetainedFrontUniversalMenus
