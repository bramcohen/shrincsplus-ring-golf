import Uniform2752RetainedFrontUniversalMenus

/-! `C5+.1b` universal `q`-independent menu shard `0` (columns `0..6`). -/
namespace Uniform2752RetainedFrontUniversalMenus
open Uniform2752RetainedFrontMenuBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000000
set_option maxRecDepth 200000

open FastLit in
noncomputable def univMenuShard0 : List (List (List UnivRow)) := eval%
  computeUnivShard 0 7

theorem univMenuShard0_eq :
    computeUnivShard 0 7 = univMenuShard0 := by
  decide +kernel

#print axioms univMenuShard0_eq
end Uniform2752RetainedFrontUniversalMenus
