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
noncomputable def univMenuCol18 : List (List UnivRow) := eval%
  computeUnivCol candidates 18

theorem univMenuCol18_eq :
    computeUnivCol candidates 18 = univMenuCol18 := by
  decide +kernel

#print axioms univMenuCol18_eq
end Uniform2752RetainedFrontUniversalMenus
