import Uniform2754ChainRepairGapFixedPoint
import Mathlib.Tactic.Ring

/-! Integer rates for a generation with two types of slots. Each premium is rounded
up before multiplying by the number of hits and dividing by the common scale. -/
namespace Uniform2754.GapFixed

def ratio (p t : ℚ) := t / (1+p*t)

theorem ratio_mono {p t u : ℚ} (hp : 0 ≤ p) (ht : 0 ≤ t) (h : t ≤ u) :
    ratio p t ≤ ratio p u := by
  have ht' := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hp ht)
  have hu' := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hp (ht.trans h))
  rw [ratio,ratio,div_le_div_iff₀ ht' hu']
  calc t*(1+p*u) = t+p*t*u := by ring
    _ ≤ u+p*t*u := add_le_add h le_rfl
    _ = u*(1+p*t) := by ring

def slot (D : ℕ) (p v : ℚ) (k : ℕ) :=
  up (ratio p ((read (power D k) - 1)*v))

theorem slot_le {D : ℕ} {p v : ℚ} (hD : 1 ≤ read D) (hp : 0 ≤ p) (hv : 0 ≤ v)
    (k : ℕ) : ratio p ((read D ^ k - 1)*v) ≤ read (slot D p v k) := by
  refine le_trans (ratio_mono hp (mul_nonneg (sub_nonneg.mpr (one_le_pow₀ hD)) hv) ?_) (up_le _)
  exact mul_le_mul_of_nonneg_right (sub_le_sub (power_le D k) le_rfl) hv

def quotient (z d : ℕ) := (z+d-1)/d

theorem quotient_le (z : ℕ) {d : ℕ} (hd : 0 < d) :
    read z / d ≤ read (quotient z d) := by
  have h : z ≤ quotient z d * d := by
    have eq := Nat.div_add_mod (z+d-1) d
    have lt := Nat.mod_lt (z+d-1) hd
    rw [Nat.mul_comm d] at eq
    unfold quotient
    omega
  unfold read
  rw [div_right_comm]
  apply div_le_div_of_nonneg_right _ unitPos.le
  apply (div_le_iff₀ (by exact_mod_cast hd : (0:ℚ) < d)).mpr
  exact_mod_cast h

def level (D : ℕ) (p v : ℚ) (k a b d : ℕ) :=
  quotient (a * slot D p v (2*k) + b * slot D p v (1*k)) d

theorem level_le {D : ℕ} {p v : ℚ} (hD : 1 ≤ read D) (hp : 0 ≤ p) (hv : 0 ≤ v)
    (k a b : ℕ) {d : ℕ} (hd : 0 < d) :
    (a * ratio p ((read D ^ (2*k) - 1)*v) + b * ratio p ((read D ^ (1*k) - 1)*v)) / d ≤
      read (level D p v k a b d) := by
  unfold level
  refine le_trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg d)) (quotient_le _ hd)
  refine (add_le_add (mul_le_mul_of_nonneg_left (slot_le hD hp hv (2*k)) (Nat.cast_nonneg a))
    (mul_le_mul_of_nonneg_left (slot_le hD hp hv (1*k)) (Nat.cast_nonneg b))).trans ?_
  unfold read
  push_cast
  exact le_of_eq (by ring)

#print axioms slot_le
#print axioms quotient_le
#print axioms level_le
end Uniform2754.GapFixed
