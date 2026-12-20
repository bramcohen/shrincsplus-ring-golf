import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A copy with a nonempty label sends it left, right or to both children.
The weighted Delannoy recurrence records ordered copies with one factor
per copy. Geometric decay outside the first row and column bounds
arbitrary multiplicities using the two single-copy coefficients. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Requests
noncomputable section

def copies (a : ℝ) : ℕ → ℕ → ℝ
  | 0, l => a^l
  | k+1, 0 => a^(k+1)
  | k+1, l+1 => a * (copies a k (l+1) + copies a (k+1) l + copies a k l)

variable {a r : ℝ}

theorem copies_symm (a : ℝ) (k l : ℕ) : copies a k l = copies a l k := by
  induction k generalizing l with
  | zero => cases l <;> simp [copies]
  | succ k ih =>
    induction l with
    | zero => simp [copies]
    | succ l il =>
      rw [copies,copies.eq_3 a l k,ih (l+1),ih l,il,add_comm (copies a (l+1) k)]

theorem one_one (a : ℝ) : copies a 1 1 = a + 2*a^2 := by
  simp [copies]; ring

theorem boundary (ha : 0 ≤ a) (hr : 2*a ≤ r) (k : ℕ) :
    copies a (k+1) 1 ≤ (a + 2*a^2) * r^k := by
  have har : a ≤ r := by linarith
  have hr0 := ha.trans har
  induction k with
  | zero => simp [one_one]
  | succ k ih =>
    rw [copies,copies.eq_2 a (k+1),copies.eq_2 a k,pow_succ r]
    have ht : a^(k+1+1) + a^(k+1) ≤ (a+2*a^2)*r^k := by
      calc
        _ = (a+a^2)*a^k := by ring
        _ ≤ _ := mul_le_mul (by nlinarith) (pow_le_pow_left₀ ha har k)
          (by positivity) (by positivity)
    calc
      _ ≤ a * (2 * ((a+2*a^2)*r^k)) := mul_le_mul_of_nonneg_left (by linarith) ha
      _ = (a+2*a^2)*r^k*(2*a) := by ring
      _ ≤ _ := by rw [← mul_assoc _ (r^k) r]; exact mul_le_mul_of_nonneg_left hr (by positivity)

theorem both (ha : 0 ≤ a) (hr : 2*a ≤ r) (hs : a * (2*r+1) ≤ r^2) (k l : ℕ) :
    copies a (k+1) (l+1) ≤ (a + 2*a^2) * r^(k+l) := by
  have hr0 : 0 ≤ r := by linarith
  induction k generalizing l with
  | zero => rw [copies_symm]; simpa using boundary ha hr l
  | succ k ih =>
    induction l with
    | zero => rw [Nat.add_zero]; exact boundary ha hr _
    | succ l il =>
      rw [copies]
      apply (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (ih (l+1)) il)
        (ih l)) ha).trans
      have h := mul_le_mul_of_nonneg_left hs
        (show 0 ≤ (a + 2*a^2)*r^(k+l) by positivity)
      convert h using 1 <;> ring

theorem only_one (ha : 0 ≤ a) (hr : 2*a ≤ r) (k : ℕ) :
    copies a (k+1) 0 ≤ a * r^k := by
  rw [copies,pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha (by linarith) k) ha

/-- For m = n+2 requests the two nonempty suppliers may divide them
in n+1 ways. Paying d ≥ 2*r for each further request covers all splits. -/
theorem two_suppliers {d single shared : ℝ} (hr : 0 ≤ r) (hd : 2*r ≤ d)
    (hs : 0 ≤ single) (hc : 0 ≤ shared) (n : ℕ) :
    single * r^(n+1) + ((n:ℝ)+1) * shared * r^n ≤
      (single*r + shared) * d^n := by
  have h1 := pow_le_pow_left₀ hr (show r ≤ d by linarith) n
  have h2 : ((n:ℝ)+1)*r^n ≤ d^n := by
    clear h1
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      rw [pow_succ,pow_succ]
      calc
        _ ≤ ((n:ℝ)+1)*r^n*(2*r) := by
          nlinarith [show 0 ≤ (n:ℝ)*r^n*r by positivity]
        _ ≤ _ := mul_le_mul ih hd (by positivity)
          (pow_nonneg (by linarith : 0 ≤ d) n)
  rw [add_mul (single*r) shared,pow_succ',← mul_assoc,mul_right_comm _ shared]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 (mul_nonneg hs hr))
    (by rw [mul_comm shared]; exact mul_le_mul_of_nonneg_right h2 hc)

#print axioms both
#print axioms two_suppliers
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Requests
