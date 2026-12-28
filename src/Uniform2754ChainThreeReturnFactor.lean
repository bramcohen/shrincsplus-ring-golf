import Std

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three

/- UnitReturn §3. Keep the number v chosen from D until the comparison is complete.
   Of t direct departures at most a may be double, and at most r of the v are marks. -/
def returnIndex (t a r v : Nat) : Nat := min v (max (t - a) (v - r))

def returnRatio (q z : Nat) : Rat := (3/4 : Rat)^z * (1/2 : Rat)^(q-z)

def returnFactor (t a r v : Nat) : Rat := returnRatio (t-a) (returnIndex t a r v)

theorem returnIndexBounds {t a r v : Nat} (h : v ≤ t + r) :
    v-r ≤ returnIndex t a r v ∧ returnIndex t a r v ≤ min t v := by
  unfold returnIndex
  omega

theorem returnShiftBound {t a r v : Nat} (h : v ≤ t + r) :
    2 * returnIndex t a r v + (t-a-returnIndex t a r v) ≤ 2*t := by
  have := returnIndexBounds (a := a) h
  omega

private theorem rise {q z : Nat} (hz : z < q) :
    returnRatio q z ≤ returnRatio q (z+1) := by
  unfold returnRatio
  rw [show q-z = q-(z+1)+1 by omega, Rat.pow_succ, Rat.pow_succ,
    Rat.mul_assoc, Rat.mul_comm ((3/4 : Rat)) _]
  exact Rat.mul_le_mul_of_nonneg_left
    (Rat.mul_le_mul_of_nonneg_left (by decide +kernel) (Rat.pow_nonneg (by decide +kernel)))
    (Rat.pow_nonneg (by decide +kernel))

private theorem fall {q z : Nat} (hz : q ≤ z) :
    returnRatio q (z+1) ≤ returnRatio q z := by
  unfold returnRatio
  rw [show q-(z+1) = 0 by omega, show q-z = 0 by omega, Rat.pow_zero,
    Rat.mul_one, Rat.mul_one, Rat.pow_succ]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (b := 1) (by decide +kernel)
    (Rat.pow_nonneg (by decide +kernel))) (by rw [Rat.mul_one]; exact Rat.le_refl)

private theorem riseTo {q z d : Nat} (lo : z ≤ d) (hi : d ≤ q) :
    returnRatio q z ≤ returnRatio q d := by
  induction d with
  | zero => rw [show z = 0 by omega]; exact Rat.le_refl
  | succ d ih =>
    by_cases eq : z = d + 1
    · rw [eq]; exact Rat.le_refl
    exact Rat.le_trans (ih (by omega) (by omega)) (rise (by omega))

private theorem fallTo {q z d : Nat} (lo : q ≤ d) (hi : d ≤ z) :
    returnRatio q z ≤ returnRatio q d := by
  induction z with
  | zero => rw [show d = 0 by omega]; exact Rat.le_refl
  | succ z ih =>
    by_cases eq : d = z + 1
    · rw [eq]; exact Rat.le_refl
    exact Rat.le_trans (fall (by omega)) (ih (by omega))

theorem returnRatioBound {t a r v z : Nat} (lo : v-r ≤ z) (hi : z ≤ min t v) :
    returnRatio (t-a) z ≤ returnFactor t a r v := by
  unfold returnFactor returnIndex
  by_cases h : z < min v (max (t-a) (v-r))
  · exact riseTo (by omega) (by omega)
  by_cases eq : z = min v (max (t-a) (v-r))
  · rw [eq]; exact Rat.le_refl
  exact fallTo (by omega) (by omega)

theorem returnFactorNonneg (t a r v : Nat) : 0 ≤ returnFactor t a r v := by
  unfold returnFactor returnRatio
  exact Rat.mul_nonneg (Rat.pow_nonneg (by decide +kernel)) (Rat.pow_nonneg (by decide +kernel))

private theorem combine (x y p q : Rat) : x * p * (y * q) = x * y * (p * q) := by
  rw [Rat.mul_assoc, ← Rat.mul_assoc p, Rat.mul_comm p y, Rat.mul_assoc y, ← Rat.mul_assoc]

private theorem scaledRatio (d e : Nat) :
    ((3/4 : Rat)^d * (1/2 : Rat)^e) * 2^(2*d+e) = 3^d := by
  induction e with
  | zero =>
    rw [Rat.pow_zero, Rat.mul_one, Nat.add_zero]
    induction d with
    | zero => rw [Nat.mul_zero, Rat.pow_zero, Rat.pow_zero, Rat.pow_zero, Rat.mul_one]
    | succ d ih =>
      rw [show 2*(d+1) = 2*d+1+1 by omega, Rat.pow_succ, Rat.pow_succ,
        Rat.pow_succ, Rat.mul_assoc ((2 : Rat)^(2*d)), combine, ih,
        show (3/4 : Rat) * (2*2) = 3 by decide +kernel, Rat.pow_succ]
  | succ e ih =>
    rw [Rat.pow_succ, ← Rat.mul_assoc, Nat.add_succ, Rat.pow_succ, combine, ih,
      show (1/2 : Rat) * 2 = 1 by decide +kernel, Rat.mul_one]

/-- Clearing the power of two used by the integer roll. -/
theorem returnFactorScaled (t a r v : Nat) :
    returnFactor t a r v * 2^(2 * returnIndex t a r v + (t-a-returnIndex t a r v)) =
      3^returnIndex t a r v :=
  scaledRatio _ _

theorem returnFactorLeOne (t a r v : Nat) : returnFactor t a r v ≤ 1 := by
  have small (x : Rat) (hx : 0 ≤ x) (h : x ≤ 1) (n : Nat) : x^n ≤ 1 := by
    induction n with
    | zero => rw [Rat.pow_zero]; exact Rat.le_refl
    | succ n ih =>
      rw [Rat.pow_succ]
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h (Rat.pow_nonneg hx))
        (by rw [Rat.mul_one]; exact ih)
  unfold returnFactor returnRatio
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left
    (small _ (by decide +kernel) (by decide +kernel) _) (Rat.pow_nonneg (by decide +kernel)))
    (by rw [Rat.mul_one]; exact small _ (by decide +kernel) (by decide +kernel) _)

end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
