import Uniform2754LightNumericBill
import Uniform2754LightCancelUnit

/-! UNTESTED. Weight fractions may be supplied without normalization.
A cross product suffices even for rows whose own denominator is zero. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightRecordCeiling (ceil_cancel)

private theorem scale_charge (x w : ℕ × ℕ) (b r : ℕ) (hr : 0 < r) :
    charge x (r*w.1, r*w.2) b = charge x w b := by
  have move (u v z : ℕ) : u * (r*v) * z = r * (u*v*z) := by ac_rfl
  have num : x.1 * (r*w.1) * (stage b).1 * 10^15 = r * (x.1*w.1*(stage b).1*10^15) := by ac_rfl
  have den := move x.2 w.2 (stage b).2
  simp only [charge, num, den]
  exact ceil_cancel _ _ r hr

theorem charge_cross (x a b : ℕ × ℕ) (j : ℕ)
    (ha : 0 < a.2) (hb : 0 < b.2) (eq : a.1*b.2 = b.1*a.2) :
    charge x a j = charge x b j := by
  have same : (b.2*a.1, b.2*a.2) = (a.2*b.1, a.2*b.2) := by
    rw [Nat.mul_comm b.2 a.1, eq, Nat.mul_comm b.1 a.2, Nat.mul_comm b.2 a.2]
  rw [← scale_charge x a j b.2 hb, same, scale_charge x b j a.2 ha]

#print axioms charge_cross
end Uniform2754.LightNumericBill
