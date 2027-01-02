import Uniform2752RetainedFrontMenuBridge

namespace Uniform2752RetainedFrontMenuBridge
open Uniform2752FrontMenu
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

open FastLit in
noncomputable def menuShard0 : List (List (List Row)) := eval% computeMenuShard 0 1

theorem menuShard0_eq : computeMenuShard 0 1 = menuShard0 := by decide +kernel

#print axioms menuShard0_eq
end Uniform2752RetainedFrontMenuBridge
