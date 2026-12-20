import Uniform2754ChainWarmProofTraceShadowLane
import Mathlib.Data.Nat.Choose.Sum

namespace WarmCore.Intake.Shadow.AgePoly
open Finset

def coeff (a b c C d h t l : ℕ) :=
  C.choose h * 4^h * ((c-C).choose t * 2^t) * d.choose l * b^l * a^(c+(d-l))

def pack (a b c C d B : ℕ) :=
  a^c * (1+2*B)^(c-C) * (1+4*B)^C * (a+b*B)^d

def lane (a b c C d m : ℕ) :=
  ∑ h ∈ range (C+1), ∑ t ∈ range (c-C+1), ∑ l ∈ range (d+1),
    if h+t+l = m then coeff a b c C d h t l else 0

theorem expand (a b c C d B : ℕ) :
    pack a b c C d B =
      ∑ h ∈ range (C+1), ∑ t ∈ range (c-C+1), ∑ l ∈ range (d+1),
        coeff a b c C d h t l * B^(h+t+l) := by
  unfold pack
  rw [add_comm 1 (4*B), add_comm 1 (2*B), add_comm a (b*B), add_pow, add_pow, add_pow]
  rw [mul_sum (s := range (C+1)), sum_mul, mul_sum (s := range (c-C+1))]
  apply sum_congr rfl
  intro h _
  rw [sum_mul, sum_mul]
  apply sum_congr rfl
  intro t _
  rw [mul_sum]
  apply sum_congr rfl
  intro l _
  simp only [coeff, pow_add, mul_pow, Nat.cast_id, one_pow]
  ring

theorem packed {B : ℕ} (hB : 0 < B) (a b c C d m : ℕ) :
    Lane B m (pack a b c C d B) (lane a b c C d m) (pack a b c C d 1) := by
  rw [expand, expand, lane]
  simp only [one_pow, mul_one]
  apply Lane.sum
  intro h _
  apply Lane.sum
  intro t _
  apply Lane.sum
  intro l _
  exact Lane.monomial hB _ _ _

theorem truncated {B : ℕ} (hB : 0 < B) (a b c C d m : ℕ) (hm : m < 10) :
    Lane B m (a^c * (1+2*B)^(c-C) * (1+4*B)^C * ((a+b*B)^d % B^10))
      (lane a b c C d m) (pack a b c C d 1) := by
  apply (packed hB a b c C d m).replace
  unfold pack
  apply Nat.ModEq.mul_left
  exact (Nat.mod_modEq _ _).of_dvd (pow_dvd_pow B hm)

#print axioms truncated
end WarmCore.Intake.Shadow.AgePoly
