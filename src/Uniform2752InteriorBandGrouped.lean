import Uniform2752InteriorBandForm93
import Uniform2752InteriorBandForm87
import Uniform2752InteriorBandForm82
import Uniform2752InteriorBandForm77

/-! Checked layout selection. See InteriorSlotCost2752.md. -/
namespace Uniform2752InteriorBandPrice
set_option autoImplicit false
set_option synthInstance.maxSize 4096

abbrev RawTariff := List Fee × List (Nat × Nat × List (List Nat × Nat))
abbrev Grouped := Sum (Nat × Coeff) RawTariff

local instance tenEq : DecidableEq Ten := inferInstanceAs (DecidableEq (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat))
local instance coeffEq : DecidableEq Coeff :=
  (@instDecidableEqProd Ten _ tenEq
  (@instDecidableEqProd Ten _ tenEq
  (@instDecidableEqProd Ten _ tenEq
  (@instDecidableEqProd Ten _ tenEq
  (@instDecidableEqProd Ten _ tenEq
  (@instDecidableEqProd Ten _ tenEq
  (@instDecidableEqProd Ten _ tenEq
  (@instDecidableEqProd Ten _ tenEq
  (@instDecidableEqProd Ten _ tenEq
  (@instDecidableEqProd Ten _ tenEq
  (@instDecidableEqProd Ten _ tenEq
  (@instDecidableEqProd Ten _ tenEq
  (@instDecidableEqProd Ten _ tenEq
  (@instDecidableEqProd Ten _ tenEq
  tenEq))))))))))))))
instance groupedEq : DecidableEq Grouped := by unfold Grouped; infer_instance

def packT (T : Tariff) : RawTariff :=
  (T.fees,T.columns.map fun c => (c.count,c.shift,c.pairs))

def unpackT (r : RawTariff) : Tariff :=
  ⟨r.1,r.2.map fun c => ⟨c.1,c.2.1,c.2.2⟩⟩

theorem unpack_pack (T : Tariff) : unpackT (packT T) = T := by
  simp [unpackT,packT,List.map_map,Function.comp_def]

def layout (n : Nat) (u : Coeff) : Tariff :=
  if n = 93 then Form93.expand u else if n = 87 then Form87.expand u
  else if n = 82 then Form82.expand u else Form77.expand u

def group (T : Tariff) : Grouped :=
  let n := T.fees.length
  let u := coefficients T
  if packT (layout n u) = packT T then .inl (n,u) else .inr (packT T)

def priceF (P : Consts) (g : Grouped) (y : List Nat) : List Nat × Nat :=
  match g with
  | .inl (n,u) =>
    if n = 93 then Form93.eval u P y else if n = 87 then Form87.eval u P y
    else if n = 82 then Form82.eval u P y else Form77.eval u P y
  | .inr r => price P (unpackT r) y

theorem layout_eq (P : Consts) (n : Nat) (u : Coeff) (y : List Nat) :
    priceF P (.inl (n,u)) y = price P (layout n u) y := by
  simp only [priceF,layout,Form93.eval_eq,Form87.eval_eq,Form82.eval_eq,Form77.eval_eq]
  repeat' first | rfl | split

theorem price_grouped (P : Consts) (T : Tariff) (y : List Nat) :
    priceF P (group T) y = price P T y := by
  unfold group
  dsimp only
  split
  · rename_i h
    have e := congrArg unpackT h
    rw [unpack_pack,unpack_pack] at e
    rw [layout_eq,e]
  · simp only [priceF,unpack_pack]

#print axioms price_grouped
end Uniform2752InteriorBandPrice
