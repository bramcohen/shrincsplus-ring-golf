import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.Packed
open Finset
set_option maxHeartbeats 1200000

/-- The low digits of a product contain a convolution if the radix
is large enough to prevent carry. The proof only needs upper bounds
for the operand digits through the requested index. -/
def get (r x n : ℕ) := x / r^n % r

variable {r x y n a b : ℕ}

theorem expand (r x n : ℕ) :
    x % r^n = ∑ i ∈ range n, r^i * get r x i := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih => rw [sum_range_succ,pow_succ,Nat.mod_mul,ih,get]

theorem truncated (r x y n : ℕ) :
    (x*y) % r^(n+1) =
      (∑ i ∈ range (n+1), get r x i * (r^i * (y % r^(n-i+1)))) % r^(n+1) := by
  rw [← Nat.mod_mul_mod x y (r^(n+1)),expand r x,sum_mul,sum_nat_mod,
    sum_nat_mod _ _ (fun i => get r x i * (r^i * (y % r^(n-i+1))))]
  refine congrArg (fun z => z % r^(n+1)) (sum_congr rfl fun i hi => ?_)
  have h := mem_range.mp hi
  have e : r^(n+1) = r^i * r^(n-i+1) := by rw [← pow_add]; congr 1; omega
  rw [mul_comm (r^i),mul_assoc,e,← Nat.mul_mod_mod (get r x i) (r^i*y),
    Nat.mul_mod_mul_left]

theorem bounds (hr : 0 < r) (y n : ℕ) :
    r^n * get r y n ≤ y % r^(n+1) ∧
      y % r^(n+1) ≤ r^n * (get r y n+1) := by
  rw [pow_succ,Nat.mod_mul,get,mul_add,mul_one]
  have h := Nat.mod_lt y (pow_pos hr n)
  exact ⟨Nat.le_add_left _ _, by rw [add_comm]; exact Nat.add_le_add_left h.le _⟩

theorem convolution_bounds (hr : 0 < r)
    (hx : ∀ i ≤ n, get r x i ≤ a) (hy : ∀ i ≤ n, get r y i ≤ b)
    (fit : (n+1)*a*(b+1) < r) :
    ∑ i ∈ range (n+1), get r x i * get r y (n-i) ≤ get r (x*y) n ∧
      get r (x*y) n ≤ (n+1)*a*(b+1) := by
  let f := fun i => get r x i * (r^i * (y % r^(n-i+1)))
  have hp : ∀ i ≤ n, r^i * r^(n-i) = r^n := by
    intro i h; rw [← pow_add,Nat.add_sub_of_le h]
  have hu : ∑ i ∈ range (n+1), f i ≤ (n+1)*a*(b+1)*r^n := by
    calc
      _ ≤ ∑ _i ∈ range (n+1), a * (r^n * (b+1)) := by
        refine sum_le_sum fun i hi => ?_
        have h : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
        refine Nat.mul_le_mul (hx i h) ?_
        have h' := (bounds hr y (n-i)).2.trans
          (Nat.mul_le_mul_left _ (Nat.add_le_add_right (hy _ (Nat.sub_le n i)) 1))
        simpa only [← mul_assoc,hp i h] using Nat.mul_le_mul_left (r^i) h'
      _ = (n+1)*a*(b+1)*r^n := by rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_id]; ring
  have hf : ∑ i ∈ range (n+1), f i < r^(n+1) := by
    rw [pow_succ']; exact hu.trans_lt (Nat.mul_lt_mul_of_pos_right fit (pow_pos hr n))
  rw [show get r (x*y) n = (x*y) / r^n % r from rfl]
  rw [← Nat.mod_mul_right_div_self (x*y),← pow_succ,truncated,Nat.mod_eq_of_lt hf]
  refine ⟨?_, Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self _ _).trans hu) (pow_pos hr n)⟩
  rw [Nat.le_div_iff_mul_le (pow_pos hr n),sum_mul]
  refine sum_le_sum fun i hi => ?_
  have h : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [mul_assoc,mul_comm (get r y _)]
  refine Nat.mul_le_mul_left _ ?_
  have h' := Nat.mul_le_mul_left (r^i) (bounds hr y (n-i)).1
  simpa only [← mul_assoc,hp i h] using h'

#print axioms convolution_bounds
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.Packed
