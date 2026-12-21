import Uniform2754LateExactPrefixSlots
import Uniform2754LateWeightedReserve

/-! When the inactive count exceeds the remaining number of slots, all
available slots can be charged at the larger rate. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted


structure Rates where
  plain : ℚ
  old : ℚ

namespace Rates

def total (p : Rates) (y x : ℕ) :=
  p.plain * y + x * (p.old-p.plain)

theorem expand (p : Rates) (y x : ℕ) (le : x ≤ y) :
    p.total y x = p.plain * (↑(y-x) : ℚ) + p.old * x := by
  rw [Nat.cast_sub le]
  unfold total
  ring

theorem grow {p : Rates} (a : 0 ≤ p.plain) (b : 0 ≤ p.old) {y z : ℕ} (le : y ≤ z)
    (x : ℕ) : p.total y (min x y) ≤ p.total z (min x z) := by
  rw [expand _ _ _ (min_le_right _ _),expand _ _ _ (min_le_right _ _)]
  exact add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) a)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) b)

theorem pool_bound {U low high ret : ℚ} (hu : 1 ≤ U) (lo : 0 ≤ low) (ord : low ≤ high)
    (hr : ret ≤ high) (f c x : ℕ) :
    ret * c + U * (high * (min x f : ℕ) + low * (↑(f-min x f) : ℚ)) ≤
      (Rates.mk (max (U*low) ret) (U*high)).total (f+c) (min x (f+c)) := by
  let p := max (U*low) ret
  have h1 : ret ≤ p := le_max_right _ _
  have h2 : U*low ≤ p := le_max_left _ _
  have h3 : p ≤ U*high := max_le (mul_le_mul_of_nonneg_left ord (by linarith))
    (hr.trans (le_mul_of_one_le_left (lo.trans ord) hu))
  have h4 : (min x f : ℕ) ≤ min x (f+c) := by omega
  have h5 := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℚ) |>.mpr h4)
    (sub_nonneg.mpr h3)
  rw [Nat.cast_sub (min_le_right _ _)]
  unfold total
  simp only [Nat.cast_add]
  change _ ≤ p * _ + _ * (U*high-p)
  linarith only [h5,mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℚ) c),
    mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr
      (Nat.cast_le (α := ℚ) |>.mpr (min_le_right x f)))]

#print axioms pool_bound
end Rates
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
