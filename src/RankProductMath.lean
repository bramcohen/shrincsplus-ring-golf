import Uniform2752UnrankSplit
import Alias29StartBase

/-! §3.4. Unsigned comparison and subtraction of a 64-by-64 product
from a two-word residual. Even for two maximal factors the high word
has room for the low borrow. The branch therefore needs one BLTU. -/

namespace Alias29.U2752.RankProduct
open RiscvZkvm.Rv64 Uniform2752.Rank.WordScan
set_option autoImplicit false

def lo (z : Wide) := z.setWidth 64
def hi (z : Wide) := z.extractLsb' 64 64
def wide (x y : W) := x.setWidth 128 * y.setWidth 128
def borrow (a b : W) : W := if a.ult b then 1 else 0
def adjusted (z : Wide) (x y : W) := rv64_mulhu x y + borrow (lo z) (x * y)

theorem low_mul (x y : W) : x * y = lo (wide x y) := by
  simp only [lo, wide, BitVec.setWidth_mul _ _ (by decide : 64 ≤ 128),
    BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 128), BitVec.setWidth_eq]

theorem high_mul (x y : W) : rv64_mulhu x y = hi (wide x y) :=
  BitVec.setWidth_ushiftRight_eq_extractLsb

theorem limbs (z : Wide) :
    (lo z).toNat = z.toNat % 2^64 ∧ (hi z).toNat = z.toNat / 2^64 := by
  rw [lo, BitVec.toNat_setWidth, hi, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (show z.toNat / 2^64 < 2^64 by have := z.isLt; omega)]
  exact ⟨rfl,rfl⟩

theorem high_room (x y : W) : (hi (wide x y)).toNat + 1 < 2^64 := by
  have bound : x.toNat * y.toNat ≤ (2^64-1)*(2^64-1) := Nat.mul_le_mul
    (Nat.le_pred_of_lt x.isLt) (Nat.le_pred_of_lt y.isLt)
  rw [(limbs _).2, wide, BitVec.toNat_mul, BitVec.toNat_setWidth_of_le (by decide),
    BitVec.toNat_setWidth_of_le (by decide), Nat.mod_eq_of_lt (by omega)]
  omega

theorem adjusted_eq (z : Wide) (x y : W) :
    (adjusted z x y).toNat = (hi (wide x y)).toNat +
      (if (lo z).toNat < (lo (wide x y)).toNat then 1 else 0) := by
  have room := high_room x y
  simp only [adjusted, low_mul, high_mul, borrow, BitVec.ult_eq_decide, decide_eq_true_eq]
  split <;> rw [BitVec.toNat_add_of_lt] <;> simp only [BitVec.reduceToNat] <;> omega

theorem compare (z : Wide) (x y : W) :
    (hi z).toNat < (adjusted z x y).toNat ↔ z < wide x y := by
  rw [adjusted_eq, BitVec.lt_def, (limbs z).2, (limbs z).1, (limbs _).1, (limbs _).2]
  split <;> omega

theorem subtract (z : Wide) (x y : W) (skip : ¬ z < wide x y) :
    lo z - x * y = lo (z - wide x y) ∧
    hi z - adjusted z x y = hi (z - wide x y) := by
  have enough := BitVec.le_def.mpr (not_lt.mp (mt BitVec.lt_def.mpr skip))
  have high := BitVec.le_def.mpr (not_lt.mp (mt (compare z x y).mp skip))
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [low_mul, BitVec.toNat_sub, (limbs z).1, (limbs _).1, (limbs _).1,
      BitVec.toNat_sub_of_le enough]
    have := BitVec.le_def.mp enough
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le high, adjusted_eq, (limbs z).1, (limbs z).2,
      (limbs _).1, (limbs _).2, (limbs _).2, BitVec.toNat_sub_of_le enough]
    have := BitVec.le_def.mp enough
    split <;> omega

#print axioms low_mul
#print axioms high_mul
#print axioms high_room
#print axioms adjusted_eq
#print axioms compare
#print axioms subtract
end Alias29.U2752.RankProduct
