import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity.Core
import Mathlib.Tactic.Ring
namespace Uniform2754.Small
open Finset
set_option maxHeartbeats 2000000
noncomputable section

/-- The older W cohort is charged once. The other three cohorts are charged twice.
    This distinction is also needed at the terminal boundary. -/
def factor (d : ℚ) (x y h w : ℕ) := (d^2)^(x+y+h) * d^w

theorem terminal_factor {d : ℚ} (hd : 1 ≤ d) (x y h w : ℕ) :
    d^(h+w) ≤ factor d x y h w := by
  unfold factor
  rw [← pow_mul, ← pow_add]
  exact pow_le_pow_right₀ hd (by omega)

theorem charge_identity (d : ℚ) (x y h w : ℕ) :
    d^(h+w) * ((d^2)^(x+y) * d^h) = factor d x y h w := by
  unfold factor
  rw [pow_add (d^2) (x+y), ← pow_mul d 2 h, mul_comm 2 h, pow_mul d h 2, pow_add d h w, pow_two (d^h)]
  ring

theorem shift {d : ℚ} (hd : 1 ≤ d) {k x y h t l a b i : ℕ}
    (balance : i+a+b=k+t+l) :
    factor d (y+b) a x (h-l) ≤ (d^2)^(k+t+l-i) * ((d^2)^(x+y)*d^h) := by
  have hz : 0 ≤ d := by linarith
  have eq : y+b+a+x=k+t+l-i+(x+y) := by omega
  unfold factor
  rw [eq,pow_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hd (Nat.sub_le _ _)) (by positivity)) (by positivity)

variable {I : Type} [Fintype I]

/-- The scalar arithmetic has a price indexed only by the follower count and
    the total recently eligible population. It need not store X, Y, H and W. -/
theorem propagate {d : ℚ} (hd : 1 ≤ d) (k x y h w : ℕ)
    (t l a b i : I → ℕ) (mass next : I → ℚ) (T : ℕ → ℚ) (bound : ℚ)
    (balance : ∀ u, i u+a u+b u=k+t u+l u)
    (pos : ∀ u, 0 ≤ mass u) (nt : ∀ u, 0 ≤ T u)
    (step : ∀ u, next u ≤ T (i u) * factor d (y+b u) (a u) x (h-l u))
    (price : ∑ u, mass u * (T (i u)*(d^2)^(k+t u+l u-i u)) ≤ bound*d^(h+w)) :
    ∑ u, mass u * next u ≤ bound * factor d x y h w := by
  have hz : 0 ≤ d := by linarith
  have hp := mul_le_mul_of_nonneg_right price
    (show 0 ≤ (d^2)^(x+y) * d^h by positivity)
  rw [mul_assoc bound,charge_identity,sum_mul] at hp
  refine le_trans (sum_le_sum ?_) hp
  intro u _
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((step u).trans (mul_le_mul_of_nonneg_left (shift hd (h:=h) (x:=x) (y:=y)
      (balance u)) (nt _))) (pos u)

theorem terminal {d V T : ℚ} (hd : 1 ≤ d) (nt : 0 ≤ T) (x y h w : ℕ)
    (price : V ≤ T*d^(h+w)) : V ≤ T * factor d x y h w :=
  price.trans (mul_le_mul_of_nonneg_left (terminal_factor hd x y h w) nt)

#print axioms terminal
#print axioms propagate
end
end Uniform2754.Small
