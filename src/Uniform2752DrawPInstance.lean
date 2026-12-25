import Uniform2754DrawPDigest
import Uniform2754DrawPMap
import Uniform2754DrawPLayout
import Uniform2754DrawPExactDraw
import Uniform2754DrawPCallsDraw
import Uniform2754DrawPScale
import Uniform2754DrawPPrice
import Uniform2754DrawPDraw
set_option autoImplicit false

/-! UNTESTED port of `Uniform2754DrawPInstance`.  `P` (`Alias29.U2754.DigestP.Point`) is the parametric family of the 2,754
digest draw: `⟨h, hh, T, hT⟩` with `K = 29 * h` (a point of the family, not a price sheet).  The 2,754 file picks the
reference point `P0 = ⟨151, _, 98791, _⟩` (K = 4379) and proves it equals the fixed 2,754 modules (`acceptance_inst`,
`ratio_inst`, `copies_inst`, `cardinality_inst` with 2^81*39*135*255^15*16773*4379*98791 ...).  Those equalities are about the
fixed 2,754 objects and stay in the 2,754 file; for 2,752 the reference point is a parameter `P0` (any point with `0 < P0.K`),
and only what the scaling arguments use is kept: `P0.K` as the scale denominator (2,754: 4379), and the two scaling lemmas
(`ratio_scale`, `unitCap_scale`, previously in `HeaderP.All`).  The dependent modules `Uniform2754DrawP*` are
family-parametric and are imported under their names. -/
namespace Short2755.Primary.RootGame.Alias29.Draw2754P.Instance2752
noncomputable section

/-- The scale of the point `P` relative to the reference point `P0` (2,754: `P.K / 4379`). -/
def rel (P0 P : _root_.Alias29.U2754.DigestP.Point) : ℚ := (P.K : ℚ) / (P0.K : ℚ)

theorem K_pos (P : _root_.Alias29.U2754.DigestP.Point) : 0 < P.K :=
  Nat.mul_pos (by norm_num) P.hpos

theorem rel_pos (P0 P : _root_.Alias29.U2754.DigestP.Point) : 0 < rel P0 P :=
  div_pos (Nat.cast_pos.mpr (K_pos P)) (Nat.cast_pos.mpr (K_pos P0))

theorem rel_self (P0 : _root_.Alias29.U2754.DigestP.Point) : rel P0 P0 = 1 :=
  div_self (Nat.cast_ne_zero.mpr (K_pos P0).ne')

theorem ratio_scale (P0 P : _root_.Alias29.U2754.DigestP.Point) :
    Draw2754P.ratio P = rel P0 P * Draw2754P.ratio P0 := by
  have h : (P0.K : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (K_pos P0).ne'
  unfold rel Draw2754P.ratio
  push_cast
  field_simp

theorem unitCap_scale (P0 P : _root_.Alias29.U2754.DigestP.Point) (k : Fin 3) :
    Draw2754P.unitCap P k = rel P0 P * Draw2754P.unitCap P0 k := by
  rw [Draw2754P.cap_scale P k, Draw2754P.cap_scale P0 k, ratio_scale P0 P]
  ring

#print axioms ratio_scale
#print axioms unitCap_scale
end
end Short2755.Primary.RootGame.Alias29.Draw2754P.Instance2752
