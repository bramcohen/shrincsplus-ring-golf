import Uniform2752RetainedFrontMenuBridge

namespace Uniform2752RetainedFrontMenuBridge
open Uniform2752FrontMenu
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

open FastLit in
noncomputable def menuShard4 : List (List (List Row)) := eval% computeMenuShard 8 13

theorem menuShard4_eq : computeMenuShard 8 13 = menuShard4 := by decide +kernel

#print axioms menuShard4_eq
end Uniform2752RetainedFrontMenuBridge
