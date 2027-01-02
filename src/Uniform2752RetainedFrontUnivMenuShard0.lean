import Uniform2752RetainedFrontUnivMenuCol0
import Uniform2752RetainedFrontUnivMenuCol1
import Uniform2752RetainedFrontUnivMenuCol2
import Uniform2752RetainedFrontUnivMenuCol3
import Uniform2752RetainedFrontUnivMenuCol4
import Uniform2752RetainedFrontUnivMenuCol5
import Uniform2752RetainedFrontUnivMenuCol6

/-! `C5+.1b` universal `q`-independent menu shard `0` (columns `0..6`). -/
namespace Uniform2752RetainedFrontUniversalMenus
open Uniform2752RetainedFrontMenuBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

noncomputable def univMenuShard0 : List (List (List UnivRow)) :=
  [univMenuCol0,
    univMenuCol1,
    univMenuCol2,
    univMenuCol3,
    univMenuCol4,
    univMenuCol5,
    univMenuCol6]

theorem univMenuShard0_eq :
    computeUnivShard 0 7 = univMenuShard0 := by
  unfold computeUnivShard univMenuShard0
  change [computeUnivCol candidates 0,
    computeUnivCol candidates 1,
    computeUnivCol candidates 2,
    computeUnivCol candidates 3,
    computeUnivCol candidates 4,
    computeUnivCol candidates 5,
    computeUnivCol candidates 6] =
    [univMenuCol0,
      univMenuCol1,
      univMenuCol2,
      univMenuCol3,
      univMenuCol4,
      univMenuCol5,
      univMenuCol6]
  simp only [univMenuCol0_eq,
    univMenuCol1_eq,
    univMenuCol2_eq,
    univMenuCol3_eq,
    univMenuCol4_eq,
    univMenuCol5_eq,
    univMenuCol6_eq]

#print axioms univMenuShard0_eq
end Uniform2752RetainedFrontUniversalMenus
