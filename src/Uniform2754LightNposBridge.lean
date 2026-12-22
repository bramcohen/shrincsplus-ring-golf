import Uniform2754LightNpos
import Alias29Normalize

/-! UNTESTED. Bridge from the Init-only position counts of `LightNpos` to `Short2755.npos`, the count in
`Load.commonPrice`. `npos_eq` identifies them for every class, `commonPrice_fixed` rewrites the common price
with `nposFixed`, and `commonPrice_literal` with the three literals. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Load

theorem npos_eq (t : ℕ) : Short2755.npos t = Uniform2754.LightNpos.nposFixed t := by
  match t with
  | 0 => rfl
  | 1 => rfl
  | n+2 => rfl

theorem commonPrice_fixed (t : Fin 3) (j : Fin 28) :
    commonPrice t j = (Uniform2754.LightNpos.nposFixed t.val : ℚ) * common t (j.val+1) := by
  unfold commonPrice
  rw [npos_eq]

theorem commonPrice_zero (j : Fin 28) :
    commonPrice 0 j = (78517370880 : ℚ) * common 0 (j.val+1) := by
  rw [commonPrice_fixed]
  simp [Uniform2754.LightNpos.npos_zero]

theorem commonPrice_one (j : Fin 28) :
    commonPrice 1 j = (27783069696 : ℚ) * common 1 (j.val+1) := by
  rw [commonPrice_fixed]
  simp [Uniform2754.LightNpos.npos_one]

theorem commonPrice_two (j : Fin 28) :
    commonPrice 2 j = (838860800 : ℚ) * common 2 (j.val+1) := by
  rw [commonPrice_fixed]
  simp [Uniform2754.LightNpos.npos_two]

#print axioms npos_eq
#print axioms commonPrice_fixed
#print axioms commonPrice_zero
#print axioms commonPrice_one
#print axioms commonPrice_two
end Short2755.Primary.RootGame.Alias29.Load
