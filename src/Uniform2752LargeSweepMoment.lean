import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Field.Rat

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
noncomputable section

/-- Increment from the positive powers of a single new marker. The
index i corresponds to power i+1 in EarlyRates.term. -/
def incr (r w : ℚ) (m : ℕ → ℚ) (k : ℕ) :=
  ∑ i ∈ range k, (k.choose (i+1) : ℚ) * r * w^(i+1) * 2048^i * m (k-(i+1))

theorem incr_power (r w z : ℚ) (k : ℕ) :
    incr r w (fun j => z^j) k = r/2048 * ((z + 2048*w)^k - z^k) := by
  rw [add_comm z,add_pow,sum_range_succ']
  simp only [pow_zero,one_mul,Nat.sub_zero,Nat.choose_zero_right,Nat.cast_one,mul_one,
    add_sub_cancel_right]
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_pow,pow_succ (2048 : ℚ)]
  ring

variable {X : Type}

def moment (S : Finset X) (p z : X → ℚ) (k : ℕ) := ∑ x ∈ S, p x * z x ^ k

theorem incr_moment (S : Finset X) (p z : X → ℚ) (r w : ℚ) (k : ℕ) :
    incr r w (moment S p z) k =
      ∑ x ∈ S, p x * (r/2048 * ((z x + 2048*w)^k - z x^k)) := by
  simp only [← incr_power,incr,moment,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun i _ => by ring

theorem update (S : Finset X) (p z : X → ℚ) (r w : ℚ) (k : ℕ) :
    moment S p z k + incr r w (moment S p z) k =
      ∑ x ∈ S, p x * ((1-r/2048)*z x^k + (r/2048)*(z x+2048*w)^k) := by
  rw [incr_moment,moment,← sum_add_distrib]
  exact sum_congr rfl fun x _ => by ring

#print axioms update
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
