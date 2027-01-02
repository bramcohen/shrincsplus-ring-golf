import Uniform2752RetainedFrontMenuBridge

namespace Uniform2752RetainedFrontMenuBridge
open Uniform2752FrontMenu
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

open FastLit in
noncomputable def menuShard1 : List (List (List Row)) := eval% computeMenuShard 1 1

theorem menuShard1_eq : computeMenuShard 1 1 = menuShard1 := by decide +kernel

#print axioms menuShard1_eq
end Uniform2752RetainedFrontMenuBridge
