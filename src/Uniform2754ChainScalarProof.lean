import Alias29PinAllInvoice
namespace Uniform2754.ChainScalarProof
open Short2755.Primary.RootGame.Alias29.Reentry.Partial Finset
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000
set_option exponentiation.threshold 10000

def x : ℚ := 77 / 2048
def layout : ℚ :=
  x + x^2 + 3*x^3 + 8*x^4 + 27*x^5 + 84*x^6 +
  280000/1048576*(4*x)^7/(1-4*x)

theorem layoutOK : 0 < layout ∧ layout < 1/25 := by decide +kernel

def rs (f : ℕ → ℚ) : ℕ → ℚ
| 0 => 0
| n+1 => rs f n + f n

theorem rs_eq (f : ℕ → ℚ) (n : ℕ) : rs f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [rs]
  | succ n ih => rw [rs,ih,sum_range_succ]

def guard (i : ℕ) : ℚ :=
  rs (fun a => (i.descFactorial a / a.factorial : ℚ) *
    rs (fun b => merged a b * x^b / b.factorial) (5-a)) 5

theorem guard_eq (i : ℕ) : guard i =
    ∑ a ∈ range 5, (i.choose a : ℚ) * ∑ b ∈ range (5-a), merged a b * x^b / b.factorial := by
  unfold guard
  rw [rs_eq]
  apply sum_congr rfl
  intro a _
  rw [rs_eq,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,
    mul_div_cancel_left₀ _ (by positivity)]

def tailTerm (i : ℕ) : ℚ := guard i * (13*x)^i / i.factorial
def tail : ℚ := rs (fun i => tailTerm (i+11)) 67
theorem tailOK : tail ≤ 1749669341 / 2^60 := by decide +kernel

theorem tail_bound : (∑ n ∈ range 67, tailTerm (n+11)) ≤ 1749669341 / 2^60 := by
  rw [←rs_eq]
  exact tailOK

theorem combine {front : ℚ} (h : front ≤ 22924076604 / 2^60) :
    front + tail < 1 / 2^25 := by
  exact lt_of_le_of_lt (add_le_add h tailOK) (by decide +kernel)
#print axioms guard_eq
#print axioms combine
end Uniform2754.ChainScalarProof
