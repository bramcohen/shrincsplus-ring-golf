import Uniform2752RetainedFrontUniversalMenus

/-! `C5+.1b` universal `q`-independent menu shard `1` (columns `7..13`). -/
namespace Uniform2752RetainedFrontUniversalMenus
open Uniform2752RetainedFrontMenuBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000000
set_option maxRecDepth 200000

open FastLit in
noncomputable def univMenuShard1 : List (List (List UnivRow)) := eval%
  computeUnivShard 7 7

theorem univMenuShard1_eq :
    computeUnivShard 7 7 = univMenuShard1 := by
  decide +kernel

#print axioms univMenuShard1_eq
end Uniform2752RetainedFrontUniversalMenus
