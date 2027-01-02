import Uniform2752RetainedFrontUnivMenuCol14
import Uniform2752RetainedFrontUnivMenuCol15
import Uniform2752RetainedFrontUnivMenuCol16
import Uniform2752RetainedFrontUnivMenuCol17
import Uniform2752RetainedFrontUnivMenuCol18
import Uniform2752RetainedFrontUnivMenuCol19
import Uniform2752RetainedFrontUnivMenuCol20

/-! `C5+.1b` universal `q`-independent menu shard `2` (columns `14..20`). -/
namespace Uniform2752RetainedFrontUniversalMenus
open Uniform2752RetainedFrontMenuBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

noncomputable def univMenuShard2 : List (List (List UnivRow)) :=
  [univMenuCol14,
    univMenuCol15,
    univMenuCol16,
    univMenuCol17,
    univMenuCol18,
    univMenuCol19,
    univMenuCol20]

theorem univMenuShard2_eq :
    computeUnivShard 14 7 = univMenuShard2 := by
  unfold computeUnivShard univMenuShard2
  change [computeUnivCol candidates 14,
    computeUnivCol candidates 15,
    computeUnivCol candidates 16,
    computeUnivCol candidates 17,
    computeUnivCol candidates 18,
    computeUnivCol candidates 19,
    computeUnivCol candidates 20] =
    [univMenuCol14,
      univMenuCol15,
      univMenuCol16,
      univMenuCol17,
      univMenuCol18,
      univMenuCol19,
      univMenuCol20]
  simp only [univMenuCol14_eq,
    univMenuCol15_eq,
    univMenuCol16_eq,
    univMenuCol17_eq,
    univMenuCol18_eq,
    univMenuCol19_eq,
    univMenuCol20_eq]

#print axioms univMenuShard2_eq
end Uniform2752RetainedFrontUniversalMenus
