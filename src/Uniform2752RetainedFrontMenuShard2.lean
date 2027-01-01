import Uniform2752RetainedFrontMenuBridge

namespace Uniform2752RetainedFrontMenuBridge
open Uniform2752FrontMenu
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

open FastLit in
noncomputable def menuShard2 : List (List (List Row)) := eval% computeMenuShard 2 5

theorem menuShard2_eq : computeMenuShard 2 5 = menuShard2 := by decide +kernel

#print axioms menuShard2_eq
end Uniform2752RetainedFrontMenuBridge
