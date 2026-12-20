import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-! Diagonalize the two reusable pools of the third transition.
The coefficient of u records current reuse. The two future variables
are s and t, with w standing for one third. -/
namespace Uniform2754.CarrierThird
open Finset
variable {R : Type*} [CommSemiring R]

theorem split_pools (C D e u : R) (hc : C = D+e) (b c : ℕ) :
    (C+u)^b * (D+u)^c =
      ∑ j ∈ range (b+1), (b.choose j : R) * e^j * (D+u)^(b-j+c) := by
  rw [hc,show D+e+u = e+(D+u) by ring,add_pow,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [pow_add (D+u)]
  ring

theorem reuse (C D e u : R) (hc : C = D+e) (b c : ℕ) :
    (C+u)^b * (D+u)^c =
      ∑ j ∈ range (b+1), ∑ r ∈ range (b-j+c+1),
        (b.choose j : R) * e^j * ((b-j+c).choose r : R) *
        u^r * D^(b-j+c-r) := by
  rw [split_pools C D e u hc]
  refine sum_congr rfl fun j _ => ?_
  rw [add_comm D u,add_pow,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  ring

theorem third_pool (w s t : R) (hw : w*3 = 1) :
    1+s+w*t = w*(1+s+t+2) + (2*w)*s := by
  calc
    _ = w*3 + w*3*s + w*t := by rw [hw,one_mul]
    _ = _ := by ring

theorem third_input (w s t u : R) (hw : w*3 = 1) (b c : ℕ) :
    (1+s+w*t+u)^b * (1+w*(s+t)+u)^c =
      ∑ j ∈ range (b+1), ∑ r ∈ range (b-j+c+1),
        (b.choose j : R) * (2*w)^j * s^j * ((b-j+c).choose r : R) *
        u^r * (1+w*(s+t))^(b-j+c-r) := by
  have hd : w*(1+s+t+2) = 1+w*(s+t) := by
    rw [show w*(1+s+t+2) = w*3+w*(s+t) by ring,hw]
  have hc := third_pool w s t hw
  rw [hd] at hc
  rw [reuse _ _ _ _ hc]
  simp only [mul_pow,mul_assoc]

/-- The non-reused factors have bases A, B, s and D. Expand D=w(B+2)
first and then B=s+A. The exponent of s becomes the future row index. -/
theorem third_output (w A s : R) (a x j y : ℕ) :
    A^a * (s+A)^x * s^j * (w*(s+A+2))^y =
    ∑ q ∈ range (y+1), ∑ r ∈ range (x+q+1),
      (y.choose q : R) * w^y * 2^(y-q) * ((x+q).choose r : R) *
        A^(a+(x+q-r)) * s^(j+r) := by
  rw [mul_pow,add_pow (s+A) 2,mul_sum,mul_sum]
  refine sum_congr rfl fun q _ => ?_
  have step : A^a * (s+A)^x * s^j * (w^y *
      ((s+A)^q * 2^(y-q) * (y.choose q : R))) =
      (y.choose q : R) * w^y * 2^(y-q) * A^a * s^j * (s+A)^(x+q) := by
    rw [pow_add (s+A)]
    ring
  rw [step,add_pow s A,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [pow_add A,pow_add s]
  ring

#print axioms third_input
#print axioms third_output
end Uniform2754.CarrierThird
