import Uniform2752InteriorBandRates

/-! Shifted scalar ceiling before packing flags. See InteriorSlotCost2752.md. -/
namespace Uniform2752InteriorBandRates
set_option autoImplicit false

theorem round_le (n d z : Nat) (hd : 0 < d) :
    cdiv n d ≤ z ↔ n ≤ z*d := by
  rw [cdiv,← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hd,Nat.succ_mul]
  omega

theorem add_round_le (a m y c : Nat) (hy : 0 < y) :
    a + m*y ≤ c*y ↔ cdiv a y + m ≤ c := by
  constructor
  · intro h
    have l : m ≤ c := Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.le_add_left _ _) h) hy
    have e : a ≤ (c-m)*y := by rw [Nat.sub_mul]; omega
    have := (round_le a y (c-m) hy).mpr e
    omega
  · intro h
    have e := Nat.mul_le_mul_right y h
    rw [Nat.add_mul] at e
    have := (round_le a y (cdiv a y) hy).mp (Nat.le_refl _)
    omega

theorem nested_round (x m y u B : Nat) (hy : 0 < y) (hu : 0 < u) (hB : 0 < B) :
    cdiv (u*(x*(u*B) + m*y)) (y*(u*B)) = cdiv (cdiv (x*(u*B)) y + m) B := by
  have eq (z : Nat) :
      cdiv (u*(x*(u*B) + m*y)) (y*(u*B)) ≤ z ↔ cdiv (cdiv (x*(u*B)) y + m) B ≤ z := by
    rw [round_le _ _ _ (Nat.mul_pos hy (Nat.mul_pos hu hB)),round_le _ _ _ hB,
      show z*(y*(u*B)) = u*(z*B*y) by ac_rfl,
      Nat.mul_le_mul_left_iff hu,add_round_le _ _ _ _ hy]
  exact Nat.le_antisymm ((eq _).mpr (Nat.le_refl _)) ((eq _).mp (Nat.le_refl _))

def roundingBias (x y : Nat) := Nat.add (cdiv (Nat.mul x 33554432) y) 1048575

theorem shift_round (x m y : Nat) (hy : 0 < y) :
    Nat.shiftRight (Nat.add (roundingBias x y) m) 20 =
    cdiv (32*(x*33554432 + m*y)) (y*33554432) := by
  change (roundingBias x y + m) >>> 20 = cdiv (32*(x*(32*1048576) + m*y)) (y*(32*1048576))
  rw [nested_round _ _ _ _ _ hy (by decide) (by decide),Nat.shiftRight_eq_div_pow]
  change (cdiv (x*33554432) y + 1048575 + m) / 1048576 =
    (cdiv (x*33554432) y + m + 1048576 - 1) / 1048576
  congr 1
  omega

#print axioms nested_round
#print axioms shift_round
end Uniform2752InteriorBandRates
