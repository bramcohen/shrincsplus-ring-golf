import Uniform2754LateWeightedFraction
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Correctness of the integer operations used by the table checker. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

namespace Fast.F

def val (a : F) : ℚ := a.n / (a.d : ℚ)

theorem posQ (a : F) : 0 < (a.d : ℚ) := by exact_mod_cast a.pos

@[simp] theorem val_ofN (n : ℕ) : (ofN n).val = n := by simp [ofN,val]

@[simp] theorem val_times (a b : F) : (a.times b).val = a.val*b.val := by
  simp only [times,val,Nat.cast_mul,Int.cast_mul,div_mul_div_comm]

@[simp] theorem val_plus (a b : F) : (a.plus b).val = a.val+b.val := by
  unfold plus
  split
  next e =>
    simp only [val,eq_of_beq e,Int.cast_add,add_div]
  next =>
    let g := Nat.gcd a.d b.d
    let u := a.d/g
    let v := b.d/g
    have hu : u*g = a.d := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    have hv : v*g = b.d := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
    have left : 0 < u := Nat.pos_of_mul_pos_right (hu.symm ▸ a.pos)
    have right : 0 < v := Nat.pos_of_mul_pos_right (hv.symm ▸ b.pos)
    have gg : 0 < g := Nat.gcd_pos_of_pos_left _ a.pos
    change ((↑(a.n*v+b.n*u) : ℚ) / ↑(a.d*v)) = _
    simp only [val,Int.cast_add,Int.cast_mul,Int.cast_natCast,←hu,←hv,Nat.cast_mul]
    field_simp

@[simp] theorem val_neg (a : F) : a.neg.val = -a.val := by simp [neg,val,neg_div]

@[simp] theorem val_minus (a b : F) : (a.minus b).val = a.val-b.val := by
  simp [minus,sub_eq_add_neg]

@[simp] theorem val_power (a : F) (k : ℕ) : (a.power k).val = a.val^k := by
  simp [power,val,div_pow]

@[simp] theorem val_divN (a : F) (b : ℕ) : (a.divN b).val = a.val/b := by
  cases b <;> simp [divN,val,ofN,div_div]

@[simp] theorem le_iff (a b : F) : a.le b ↔ a.val ≤ b.val := by
  rw [le,decide_eq_true_eq,val,val,div_le_div_iff₀ a.posQ b.posQ]
  exact_mod_cast Iff.rfl

@[simp] theorem val_hi (a b : F) : (a.hi b).val = max a.val b.val := by
  unfold hi
  split
  next h => exact (max_eq_right ((le_iff _ _).mp h)).symm
  next h => exact (max_eq_left (le_of_not_ge (mt (le_iff _ _).mpr h))).symm

#print axioms val_plus
end Fast.F
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
