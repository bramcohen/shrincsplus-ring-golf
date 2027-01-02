import Uniform2752RetainedFrontUniversalMenus

/-! One cached universal menu column for the retained front sieve. -/
namespace Uniform2752RetainedFrontUniversalMenus
open Uniform2752RetainedFrontMenuBridge
open Uniform2752FrontBuckets (candidates)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

open FastLit in
noncomputable def univMenuCol6 : List (List UnivRow) := eval%
  computeUnivCol candidates 6

theorem univMenuCol6_eq :
    computeUnivCol candidates 6 = univMenuCol6 := by
  decide +kernel

#print axioms univMenuCol6_eq
end Uniform2752RetainedFrontUniversalMenus
