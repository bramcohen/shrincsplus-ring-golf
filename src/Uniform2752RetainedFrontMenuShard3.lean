import Uniform2752RetainedFrontMenuBridge

namespace Uniform2752RetainedFrontMenuBridge
open Uniform2752FrontMenu
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

open FastLit in
noncomputable def menuShard3 : List (List (List Row)) := eval% computeMenuShard 7 1

theorem menuShard3_eq : computeMenuShard 7 1 = menuShard3 := by decide +kernel

#print axioms menuShard3_eq
end Uniform2752RetainedFrontMenuBridge
