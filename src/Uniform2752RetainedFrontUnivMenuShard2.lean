import Uniform2752RetainedFrontUniversalMenus

/-! `C5+.1b` universal `q`-independent menu shard `2` (columns `14..20`). -/
namespace Uniform2752RetainedFrontUniversalMenus
open Uniform2752RetainedFrontMenuBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000000
set_option maxRecDepth 200000

open FastLit in
noncomputable def univMenuShard2 : List (List (List UnivRow)) := eval%
  computeUnivShard 14 7

theorem univMenuShard2_eq :
    computeUnivShard 14 7 = univMenuShard2 := by
  decide +kernel

#print axioms univMenuShard2_eq
end Uniform2752RetainedFrontUniversalMenus
