import WarmDigits2752Defs
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-! Statement and proofs; built by the lead before landing.

New module (`WarmDigits2752` of `docs/reduction/WarmRouting2752.md`): the specification of
`digit`, `cut` and `mask` (`WarmDigits2752Defs`). No carries are assumed above the digit
read: every bound is on the coefficients through `i` only.

* `cut_digit`, `right_digit`, `left_digit`: cuts, right shifts by `b·j` (index `i+j`) and
  left shifts by `b·j` (`j` zero digits).
* `digit_sum`: the digit at `i` of `Σ_{t<n} c t·2^(b t)` is `c i` (zero for `i ≥ n`) if
  `c t < 2^b` for every `t ≤ i` (nonuniform bounds; nothing above `i`).
* `add_digit`, `mul_digit`, `smul_digit`, `digit_sub`: addition, the convolution of a product,
  scalar multiplication and subtraction of a correction, under bounds through `i`.
* `and_digit`, `digit_mask`, `digit_and_mask`: bitwise and is digitwise; a mask keeps exactly the selected digits. -/
set_option autoImplicit false

namespace WarmDigits2752
open Finset Polynomial

theorem digit_eq (w b i : ℕ) : digit w b i = w / 2 ^ (b * i) % 2 ^ b := by
  rw [digit, Nat.shiftRight_eq_div_pow, Nat.one_shiftLeft]

theorem digit_pow (w b i : ℕ) : digit w b i = (w >>> (b * i)) % 2 ^ b := by
  rw [digit, Nat.one_shiftLeft]

theorem cut_eq (w b k : ℕ) : cut w b k = w % 2 ^ (b * k) := by
  rw [cut, Nat.one_shiftLeft]

theorem cut_zero (w b : ℕ) : cut w b 0 = 0 := by simp [cut_eq, Nat.mod_one]

theorem cut_succ (w b k : ℕ) : cut w b (k + 1) = cut w b k + digit w b k * 2 ^ (b * k) := by
  rw [cut_eq, cut_eq, digit_eq, show b * (k + 1) = b * k + b by ring, pow_add, Nat.mod_mul]
  ring

theorem cut_lt (w b k : ℕ) : cut w b k < 2 ^ (b * k) := cut_eq w b k ▸ Nat.mod_lt _ (by positivity)

theorem cut_eq_sum (w b k : ℕ) : cut w b k = ∑ t ∈ range k, digit w b t * 2 ^ (b * t) := by
  induction k with
  | zero => simp [cut_zero]
  | succ k ih => rw [cut_succ, ih, sum_range_succ]

theorem digit_lt (w b i : ℕ) : digit w b i < 2 ^ b := digit_pow w b i ▸ Nat.mod_lt _ (by positivity)

/-- Digits below `k` are unchanged by cutting at `k`. -/
theorem cut_digit {w b i k : ℕ} (h : i < k) : digit (cut w b k) b i = digit w b i := by
  rw [digit_eq, digit_eq, cut_eq,
    show 2 ^ (b * k) = 2 ^ (b * i) * 2 ^ (b * (k - i)) by
      rw [← pow_add, ← Nat.mul_add, Nat.add_sub_cancel' (le_of_lt h)],
    Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  exact pow_dvd_pow 2 (Nat.le_mul_of_pos_right b (by omega))

/-- Digits are read modulo `2^(b(i+1))`. -/
theorem digit_mod (w b i : ℕ) : digit (w % 2 ^ (b * (i + 1))) b i = digit w b i := by
  rw [← cut_eq]; exact cut_digit (Nat.lt_succ_self i)

theorem right_digit (w b i j : ℕ) : digit (w >>> (b * j)) b i = digit w b (i + j) := by
  rw [digit_pow, digit_pow, ← Nat.shiftRight_add, show b * j + b * i = b * (i + j) by ring]

theorem left_digit' (w b i j : ℕ) :
    digit (w <<< (b * j)) b i = if i < j then 0 else digit w b (i - j) := by
  rw [digit_eq, Nat.shiftLeft_eq]
  split
  · rename_i h
    rw [show 2 ^ (b * j) = 2 ^ (b * i) * 2 ^ (b * (j - i)) by
        rw [← pow_add, ← Nat.mul_add, Nat.add_sub_cancel' (le_of_lt h)],
      show w * (2 ^ (b * i) * 2 ^ (b * (j - i))) = 2 ^ (b * i) * (w * 2 ^ (b * (j - i))) by ring,
      Nat.mul_div_cancel_left _ (by positivity)]
    exact Nat.mod_eq_zero_of_dvd
      (Dvd.dvd.mul_left (pow_dvd_pow 2 (Nat.le_mul_of_pos_right b (by omega))) w)
  · rename_i h
    rw [digit_eq, show 2 ^ (b * i) = 2 ^ (b * (i - j)) * 2 ^ (b * j) by
        rw [← pow_add, ← Nat.mul_add, Nat.sub_add_cancel (by omega)],
      Nat.mul_div_mul_right _ _ (by positivity)]

theorem left_digit (w b i j : ℕ) :
    digit (w <<< (b * j)) b i = if j ≤ i then digit w b (i - j) else 0 := by
  rw [left_digit']
  by_cases h : j ≤ i
  · rw [if_neg (by omega), if_pos h]
  · rw [if_pos (by omega), if_neg h]

/-- A prefix of coefficients below `2^b` stays below `2^(bk)`. -/
theorem prefix_lt (c : ℕ → ℕ) (b k : ℕ) (h : ∀ t < k, c t < 2 ^ b) :
    ∑ t ∈ range k, c t * 2 ^ (b * t) < 2 ^ (b * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    have h1 := ih (fun t ht => h t (by omega))
    have h2 : c k + 1 ≤ 2 ^ b := h k (by omega)
    calc ∑ t ∈ range k, c t * 2 ^ (b * t) + c k * 2 ^ (b * k)
        < 2 ^ (b * k) + c k * 2 ^ (b * k) := by omega
      _ = (c k + 1) * 2 ^ (b * k) := by ring
      _ ≤ 2 ^ b * 2 ^ (b * k) := Nat.mul_le_mul_right _ h2
      _ = 2 ^ (b * (k + 1)) := by rw [← pow_add]; congr 1; ring

theorem digit_add_high (A R b i : ℕ) : digit (A + 2 ^ (b * (i + 1)) * R) b i = digit A b i := by
  rw [digit_eq, digit_eq, show 2 ^ (b * (i + 1)) * R = 2 ^ (b * i) * (2 ^ b * R) by
      rw [← mul_assoc, ← pow_add, ← Nat.mul_succ],
    Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]

theorem digit_small {A b i : ℕ} (h : A < 2 ^ (b * i)) : digit A b i = 0 := by
  rw [digit_eq, Nat.div_eq_of_lt h, Nat.zero_mod]

theorem digit_top {A c b i : ℕ} (hA : A < 2 ^ (b * i)) (hc : c < 2 ^ b) :
    digit (A + c * 2 ^ (b * i)) b i = c := by
  rw [digit_eq, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hA, Nat.zero_add,
    Nat.mod_eq_of_lt hc]

/-- The carry-free digit of a sum of shifted coefficients. -/
theorem digit_sum (c : ℕ → ℕ) (b n i : ℕ) (h : ∀ t ≤ i, c t < 2 ^ b) :
    digit (∑ t ∈ range n, c t * 2 ^ (b * t)) b i = if i < n then c i else 0 := by
  split
  · rename_i hi
    obtain ⟨r, rfl⟩ : ∃ r, n = (i + 1) + r := ⟨n - (i + 1), by omega⟩
    rw [sum_range_add, sum_range_succ,
      show ∑ u ∈ range r, c (i + 1 + u) * 2 ^ (b * (i + 1 + u)) =
        2 ^ (b * (i + 1)) * ∑ u ∈ range r, c (i + 1 + u) * 2 ^ (b * u) by
        rw [mul_sum]; apply sum_congr rfl; intro u _; rw [Nat.mul_add, pow_add]; ring,
      digit_add_high]
    exact digit_top (prefix_lt c b i fun t ht => h t (by omega)) (h i le_rfl)
  · rename_i hi
    apply digit_small
    calc _ < 2 ^ (b * n) := prefix_lt c b n fun t ht => h t (by omega)
      _ ≤ 2 ^ (b * i) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (by omega))

/-- No-carry addition. -/
theorem add_digit (x y b i : ℕ) (h : ∀ t ≤ i, digit x b t + digit y b t < 2 ^ b) :
    digit (x + y) b i = digit x b i + digit y b i := by
  rw [← digit_mod, Nat.add_mod, show x % 2 ^ (b * (i + 1)) = cut x b (i + 1) from (cut_eq ..).symm,
    show y % 2 ^ (b * (i + 1)) = cut y b (i + 1) from (cut_eq ..).symm, digit_mod, cut_eq_sum, cut_eq_sum, ← sum_add_distrib]
  simp only [← add_mul]
  rw [digit_sum (fun t => digit x b t + digit y b t) b (i + 1) i h, if_pos (Nat.lt_succ_self i)]

/-- Subtracting a correction: `y = x - z` digitwise when `y + z = x` has no carries through `i`. -/
theorem digit_sub {x y z b i : ℕ} (e : y + z = x) (h : ∀ t ≤ i, digit y b t + digit z b t < 2 ^ b) :
    digit y b i = digit x b i - digit z b i := by
  rw [← e, add_digit y z b i h]
  omega

/-- The digit polynomial of the low `k` digits. -/
noncomputable def poly (w b k : ℕ) : ℕ[X] := ∑ t ∈ range k, C (digit w b t) * X ^ t

theorem poly_coeff (w b k s : ℕ) : (poly w b k).coeff s = if s < k then digit w b s else 0 := by
  simp only [poly, finsetSum_coeff, coeff_C_mul_X_pow, sum_ite_eq, mem_range]

theorem poly_eval (w b k : ℕ) : (poly w b k).eval (2 ^ b) = cut w b k := by
  simp only [poly, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X, cut_eq_sum, ← pow_mul]

theorem digit_eval (p : ℕ[X]) (b i : ℕ) (h : ∀ t ≤ i, p.coeff t < 2 ^ b) :
    digit (p.eval (2 ^ b)) b i = p.coeff i := by
  rw [eval_eq_sum_range]
  simp only [← pow_mul]
  rw [digit_sum _ b _ i h]
  split
  · rfl
  · rename_i hi
    rw [coeff_eq_zero_of_natDegree_lt (by omega)]

/-- No-carry multiplication: the digit at `i` of a product is the convolution at `i`, given
bounds on the convolution coefficients through `i` only. -/
theorem mul_digit (x y b i : ℕ)
    (h : ∀ t ≤ i, ∑ j ∈ range (t + 1), digit x b j * digit y b (t - j) < 2 ^ b) :
    digit (x * y) b i = ∑ j ∈ range (i + 1), digit x b j * digit y b (i - j) := by
  have key : ∀ s ≤ i, (poly x b (i + 1) * poly y b (i + 1)).coeff s =
      ∑ j ∈ range (s + 1), digit x b j * digit y b (s - j) := by
    intro s hs
    rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply sum_congr rfl
    intro t ht
    rw [mem_range] at ht
    rw [poly_coeff, poly_coeff, if_pos (by omega), if_pos (by omega)]
  rw [← digit_mod, Nat.mul_mod, show x % 2 ^ (b * (i + 1)) = cut x b (i + 1) from (cut_eq ..).symm,
    show y % 2 ^ (b * (i + 1)) = cut y b (i + 1) from (cut_eq ..).symm, digit_mod, ← poly_eval,
    ← poly_eval, ← eval_mul, digit_eval _ b i (fun t ht => by rw [key t ht]; exact h t ht),
    key i le_rfl]

theorem digit_of_lt {a b t : ℕ} (ha : a < 2 ^ b) (ht : 1 ≤ t) : digit a b t = 0 :=
  digit_small (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right b ht)))

theorem digit_zero_of_lt {a b : ℕ} (ha : a < 2 ^ b) : digit a b 0 = a := by
  rw [digit_eq]; simp [Nat.mod_eq_of_lt ha]

/-- Scalar multiplication by `a < 2^b` without carries through `i`. -/
theorem smul_digit {a : ℕ} (x b i : ℕ) (ha : a < 2 ^ b) (h : ∀ s ≤ i, a * digit x b s < 2 ^ b) :
    digit (a * x) b i = a * digit x b i := by
  have hc : ∀ s, ∑ j ∈ range (s + 1), digit a b j * digit x b (s - j) = a * digit x b s := by
    intro s
    rw [sum_range_succ', sum_eq_zero, digit_zero_of_lt ha, Nat.sub_zero, zero_add]
    intro t _
    rw [digit_of_lt ha (by omega), zero_mul]
  rw [mul_digit a x b i (fun s hs => (hc s).symm ▸ h s hs), hc]

theorem digit_mask (sel : ℕ → Bool) (b k i : ℕ) :
    digit (mask sel b k) b i = if sel i ∧ i < k then 2 ^ b - 1 else 0 := by
  have e : mask sel b k = ∑ t ∈ range k, (if sel t then 2 ^ b - 1 else 0) * 2 ^ (b * t) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [mask, ih, sum_range_succ]
  rw [e, digit_sum _ b k i (fun t _ => by have := Nat.one_le_two_pow (n := b); split <;> omega)]
  by_cases h1 : i < k <;> by_cases h2 : sel i <;> simp [h1, h2]

theorem and_digit (x y b i : ℕ) : digit (x &&& y) b i = (digit x b i &&& digit y b i) := by
  rw [digit_pow, digit_pow, digit_pow, Nat.shiftRight_and_distrib, Nat.and_mod_two_pow]

/-- A mask keeps exactly the selected digits below `k`. -/
theorem digit_and_mask (w : ℕ) (sel : ℕ → Bool) (b k i : ℕ) :
    digit (w &&& mask sel b k) b i = if sel i ∧ i < k then digit w b i else 0 := by
  rw [and_digit, digit_mask]
  split
  · rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (digit_lt _ _ _)]
  · exact Nat.and_zero _

end WarmDigits2752
