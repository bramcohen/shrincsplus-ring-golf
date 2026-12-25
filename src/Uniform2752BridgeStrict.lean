import Uniform2752Bridge

/-! The strict row at the 2,752 candidate: the layer numerals of `Uniform2752.Bridge.Data`, the
gates and the checks by `decide +kernel`, and the per-layer search bound `stage`.

* `NS` strict: `3199870010607987969621066592200204`, `3127270784207558939199338161207618`,
  `3124360516055023266339040816760370`, `3141662660077027915844630148661146`.  Layers 1 to 3 are
  those of the 2,753 control row; only layer 0 changes.
* `NX`: layer 0 `3200990800998976256042389329134010` (the 2,752 value), layers 1 to 3 as at 2,753.
* `CT`: layer 0 `54398`, layers 1 to 3 as at 2,753 (`55563`, `55713`, `55304`).
* `Q`: `3502, 20989, 3424, 21809` (ceilings of `(NX - NS) * 10^7 / NX`).
* `SR`: the least integers satisfying the last gate with this `NS`
  (`SR = ceil (10^10 * ZR * x / (1 - ZR * (1 - x)))`, `x = KH * NS / 2^144`), which is how the
  2,753 values `11867019031, ...` arise from the 2,753 `NS`.
* `O` (offers): `722181, 898520, 1090041, 1328199`, unchanged.

A wide row is a second `Data`, checked the same way. -/
namespace Uniform2752.Bridge
open Alt131 Alias29.SearchCost
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 10000

def strict : Data where
  NX := fun
    | 0 => 3200990800998976256042389329134010
    | 1 => 3133848225165727269093951078903182
    | 2 => 3125430406857011707020086152918290
    | _ => 3148529139868753445447607718517575
  NS := fun
    | 0 => 3199870010607987969621066592200204
    | 1 => 3127270784207558939199338161207618
    | 2 => 3124360516055023266339040816760370
    | _ => 3141662660077027915844630148661146
  CT := fun | 0 => 54398 | 1 => 55563 | 2 => 55713 | _ => 55304
  Q := fun | 0 => 3502 | 1 => 20989 | 2 => 3424 | _ => 21809
  SR := fun | 0 => 11921100467 | 1 => 11974504509 | 2 => 11976707271 | _ => 11963683173
  O := fun | 0 => 722181 | 1 => 898520 | 2 => 1090041 | _ => 1328199

theorem gates_strict : ∀ i < 4, Gates strict i := by decide +kernel

theorem checks_strict : ∀ i < 4, Checks strict i := by decide +kernel

theorem stage_strict {i : ℕ} (hi : i < 4) :
    (loss i:ℝ) + (1-(chance strict i:ℝ))^(strict.O i) + (reject strict i:ℝ)^14 ≤ (pL i:ℝ) :=
  stage strict (checks_strict i hi)

#print axioms gates_strict
#print axioms stage_strict
end
end Uniform2752.Bridge
