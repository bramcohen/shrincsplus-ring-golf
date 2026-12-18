import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.Ring

namespace Uniform2754.ThreeCubic
open Finset Nat

/-- Count ordered draws by the number drawn from the first population. -/
theorem draws (B C n : ℕ) :
    (∑ i ∈ range (n+1), n.choose i * B.descFactorial i * C.descFactorial (n-i)) =
      (B+C).descFactorial n := by
  simp only [descFactorial_eq_factorial_mul_choose]
  rw [add_choose_eq, sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have h : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  calc
    _ = (n.choose i * i.factorial * (n-i).factorial) * (B.choose i * C.choose (n-i)) := by ring
    _ = _ := by rw [choose_mul_factorial_mul_factorial h]

/-- The factor W=x designates the first draw as belonging to B. -/
theorem markedDraws (B C m : ℕ) :
    (∑ i ∈ range (m+1), m.choose i * B.descFactorial (i+1) * C.descFactorial (m-i)) =
      B * (B+C-1).descFactorial m := by
  cases B with
  | zero => simp
  | succ b =>
    rw [show b+1+C-1 = b+C by omega, ← draws, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [succ_descFactorial_succ]
    ring

/-- Expand in X=x+y and A=1+z before splitting the two populations. -/
theorem expand (A X W Z : ℕ) :
    (A + 4*X) * (3*A^2 + 30*X*A + 64*X^2 + 2*W*(5*A + 32*X) + 2*Z*(A + 6*X)) =
      (3*A^3 + 42*X*A^2 + 184*X^2*A + 256*X^3) +
      W*(10*A^2 + 104*X*A + 256*X^2) + Z*(2*A^2 + 20*X*A + 48*X^2) := by
  ring

/-- Coefficients of X^n z^l in the parts independent of W and linear in W,
respectively. Z=z at lag zero, and Z=0 otherwise. -/
def base (lag n l : ℕ) :=
  [3,42,184,256].getD n 0 * (3-n).choose l +
    if lag = 0 ∧ 0 < l then [2,20,48].getD n 0 * (2-n).choose (l-1) else 0

def marked (n l : ℕ) := [10,104,256].getD n 0 * (2-n).choose l

/-- Coefficient at x^i y^(n-i) z^l. Only lag two distinguishes x from y. -/
def coeff (lag n l i : ℕ) :=
  base lag n l * n.choose i + match n with
    | 0 => 0
    | m+1 => marked m l * (if lag = 2 then
        match i with
        | 0 => 0
        | r+1 => m.choose r
      else (m+1).choose i)

def grouped (lag n l B C : ℕ) :=
  base lag n l * (B+C).descFactorial n + match n with
    | 0 => 0
    | m+1 => marked m l * ((if lag = 2 then B else B+C) * (B+C-1).descFactorial m)

private theorem first (Y m : ℕ) :
    Y.descFactorial (m+1) = Y * (Y-1).descFactorial m := by
  cases Y with
  | zero => simp
  | succ y => rw [succ_descFactorial_succ, Nat.add_sub_cancel]

theorem compress (lag n l B C : ℕ) :
    (∑ i ∈ range (n+1), coeff lag n l i * B.descFactorial i * C.descFactorial (n-i)) =
      grouped lag n l B C := by
  unfold grouped coeff
  simp only [add_mul, sum_add_distrib, mul_assoc]
  congr 1
  · rw [← mul_sum, ← draws]
    simp only [mul_assoc]
  cases n with
  | zero => simp
  | succ m =>
    by_cases h : lag = 2
    · simp only [if_pos h, sum_range_succ' _ (m+1), zero_mul, mul_zero, add_zero,
        Nat.succ_sub_succ_eq_sub, mul_assoc]
      rw [← mul_sum, ← markedDraws]
      simp only [mul_assoc]
    · simp only [if_neg h, mul_assoc]
      rw [← mul_sum, ← first, ← draws]
      simp only [mul_assoc]

/-- The ten pairs n+l ≤ 3, with any common continuation factor. -/
theorem tenTerms (lag B C D : ℕ) (weight : ℕ → ℕ → ℕ) :
    (∑ n ∈ range 4, ∑ l ∈ range (4-n),
      (∑ i ∈ range (n+1), coeff lag n l i * B.descFactorial i * C.descFactorial (n-i)) *
        D.descFactorial l * weight n l) =
    ∑ n ∈ range 4, ∑ l ∈ range (4-n), grouped lag n l B C * D.descFactorial l * weight n l := by
  simp only [compress]

def polynomial (lag x y z : ℕ) :=
  ∑ n ∈ range 4, ∑ l ∈ range (4-n), ∑ i ∈ range (n+1),
    coeff lag n l i * x^i * y^(n-i) * z^l

theorem cubic (lag x y z : ℕ) :
    polynomial lag x y z =
    (1+z + 4*(x+y)) * (3*(1+z)^2 + 30*(x+y)*(1+z) + 64*(x+y)^2 +
      2*(if lag = 2 then x else x+y)*(5*(1+z) + 32*(x+y)) +
      2*(if lag = 0 then z else 0)*((1+z) + 6*(x+y))) := by
  unfold polynomial
  rw [expand]
  by_cases h : lag = 2
  · subst lag
    simp [sum_range_succ, coeff, base, marked, List.getD, Nat.choose]
    ring
  by_cases g : lag = 0 <;>
    simp [sum_range_succ, coeff, base, marked, List.getD, Nat.choose, h, g] <;> ring

#print axioms cubic
#print axioms tenTerms
#print axioms compress

end Uniform2754.ThreeCubic
