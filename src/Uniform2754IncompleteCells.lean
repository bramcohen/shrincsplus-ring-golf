import Uniform2754IncompletePoly2
import Mathlib.Data.Nat.Bitwise
/-!
Digits in base `2^w` and the checks that read them (judeallred-f1, CH40b).

The slot and mask tables of the Incomplete suffix keep one number per cell, the coefficients of
the cell packed as digits in base `2^w`.  This file proves what the kernel checks on such numbers
mean digit by digit.

* `dg w N l`: digit `l` of `N`; `val w f n`: the number with digits `f 0, …, f (n - 1)`.
* `dg_val`, `val_dg`: digits of a number built from digits below `2^w`, and the expansion.
* `dg_sum_mul`: digit `l` of `Σ_k A_k B_k` is the sum of the convolutions of the digits, when
  that sum stays below `2^w` (no carry).
* `hm w b n`: the mask of bits `b … w - 1` of the first `n` digits; `dg_lt_of_land`: if
  `N &&& hm w b n = 0` then every digit of `N` is below `2^b`.  One `Nat.land` bounds all digits.
* `dg_le_of_round`: the rounding check.  If `E ≤ T * c` and the difference has every digit below
  `2^(w-1)` (one `land`), then digit by digit `dg E ≤ dg T * c`.
-/
namespace Uniform2754.IncompleteCells

open Finset Polynomial IncompleteKronecker

/-- Digit `l` of `N` in base `2^w`. -/
def dg (w N l : ℕ) : ℕ := N / (2 ^ w) ^ l % 2 ^ w

/-- The number with digits `f 0, …, f (n - 1)` in base `2^w`. -/
def val (w : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ := ∑ l ∈ range n, f l * (2 ^ w) ^ l

theorem dg_lt (w N l : ℕ) : dg w N l < 2 ^ w := Nat.mod_lt _ (by positivity)

theorem dg_val (w : ℕ) (f : ℕ → ℕ) (n : ℕ) (hf : ∀ l, f l < 2 ^ w) (hz : ∀ l, n ≤ l → f l = 0)
    (i : ℕ) : dg w (val w f n) i = f i := by
  let P : ℕ[X] := ∑ l ∈ range n, C (f l) * X ^ l
  have hc : ∀ j, P.coeff j = f j := by
    intro j
    simp only [P, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [sum_ite_eq]
    split_ifs with h
    · rfl
    · rw [hz j (by simpa using h)]
  have he : P.eval (2 ^ w) = val w f n := by
    simp only [P, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, val]
  have := kron_coeff (2 ^ w) P (fun j => by rw [hc]; exact hf j) i
  rw [he, hc] at this
  exact this

theorem dg_succ (w N l : ℕ) : dg w N (l + 1) = dg w (N / 2 ^ w) l := by
  unfold dg
  rw [pow_succ', Nat.div_div_eq_div_mul]

theorem dg_zero_of_lt (w N n l : ℕ) (hN : N < (2 ^ w) ^ n) (hl : n ≤ l) : dg w N l = 0 := by
  unfold dg
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hN (Nat.pow_le_pow_right (by positivity) hl)), Nat.zero_mod]

theorem val_dg (w : ℕ) (n : ℕ) : ∀ N, N < (2 ^ w) ^ n → val w (dg w N) n = N := by
  induction n with
  | zero => intro N h; simp [val] at h ⊢; omega
  | succ n ih =>
    intro N h
    have hx : 0 < 2 ^ w := by positivity
    have h' : N / 2 ^ w < (2 ^ w) ^ n := by
      rw [Nat.div_lt_iff_lt_mul hx, ← pow_succ]; exact h
    unfold val
    rw [sum_range_succ']
    simp only [dg_succ, pow_succ, ← mul_assoc]
    rw [← sum_mul]
    change val w (dg w (N / 2 ^ w)) n * 2 ^ w + dg w N 0 * (2 ^ w) ^ 0 = N
    rw [ih _ h', pow_zero, mul_one]
    unfold dg
    rw [pow_zero, Nat.div_one, mul_comm]
    exact Nat.div_add_mod N (2 ^ w)

theorem val_lt (w : ℕ) (f : ℕ → ℕ) (n : ℕ) (hf : ∀ l, f l < 2 ^ w) : val w f n < (2 ^ w) ^ n := by
  induction n with
  | zero => simp [val]
  | succ n ih =>
    unfold val at ih ⊢
    rw [sum_range_succ, pow_succ]
    have := hf n
    calc ∑ x ∈ range n, f x * (2 ^ w) ^ x + f n * (2 ^ w) ^ n
        < (2 ^ w) ^ n + f n * (2 ^ w) ^ n := by omega
      _ = (f n + 1) * (2 ^ w) ^ n := by ring
      _ ≤ 2 ^ w * (2 ^ w) ^ n := Nat.mul_le_mul_right _ this
      _ = (2 ^ w) ^ n * 2 ^ w := mul_comm _ _

/-- Convolution of two digit sequences. -/
def conv (f g : ℕ → ℕ) (l : ℕ) : ℕ := ∑ i ∈ range (l + 1), f i * g (l - i)

theorem val_mul (w n : ℕ) (f g : ℕ → ℕ) (hf : ∀ i, n < i → f i = 0) (hg : ∀ i, n < i → g i = 0) :
    val w f (n + 1) * val w g (n + 1) = val w (conv f g) (2 * n + 1) := by
  unfold val conv
  rw [← IncompletePoly2.cauchy f g n n (2 * n) (2 ^ w) hf hg (by omega)]

theorem val_sum {ι : Type} (w n : ℕ) (s : Finset ι) (f : ι → ℕ → ℕ) :
    ∑ k ∈ s, val w (f k) n = val w (fun l => ∑ k ∈ s, f k l) n := by
  unfold val
  rw [sum_comm]
  exact sum_congr rfl fun l _ => by rw [sum_mul]

theorem conv_zero (f g : ℕ → ℕ) (n l : ℕ) (hf : ∀ i, n < i → f i = 0) (hg : ∀ i, n < i → g i = 0)
    (hl : 2 * n + 1 ≤ l) : conv f g l = 0 := by
  unfold conv
  refine sum_eq_zero fun i hi => ?_
  rw [mem_range] at hi
  by_cases h : n < i
  · rw [hf i h, zero_mul]
  · rw [hg (l - i) (by omega), mul_zero]

/-- A sum of products of numbers of at most `n + 1` digits is the number whose digits are the
summed convolutions (before any carry). -/
theorem sum_mul_eq_val {ι : Type} (w n : ℕ) (s : Finset ι) (A B : ι → ℕ)
    (hA : ∀ k ∈ s, A k < (2 ^ w) ^ (n + 1)) (hB : ∀ k ∈ s, B k < (2 ^ w) ^ (n + 1)) :
    ∑ k ∈ s, A k * B k = val w (fun l => ∑ k ∈ s, conv (dg w (A k)) (dg w (B k)) l) (2 * n + 1) := by
  have hz : ∀ k ∈ s, ∀ i, n < i → dg w (A k) i = 0 := fun k hk i hi => dg_zero_of_lt w _ (n + 1) i (hA k hk) hi
  have hz' : ∀ k ∈ s, ∀ i, n < i → dg w (B k) i = 0 := fun k hk i hi => dg_zero_of_lt w _ (n + 1) i (hB k hk) hi
  rw [← val_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [← val_mul w n _ _ (hz k hk) (hz' k hk), val_dg w _ _ (hA k hk), val_dg w _ _ (hB k hk)]

/-- **Digits of a sum of products.**  Numbers of at most `n + 1` digits, multiplied in pairs and
added: when the summed convolutions stay below `2^w`, they are the digits. -/
theorem dg_sum_mul {ι : Type} (w n : ℕ) (s : Finset ι) (A B : ι → ℕ)
    (hA : ∀ k ∈ s, A k < (2 ^ w) ^ (n + 1)) (hB : ∀ k ∈ s, B k < (2 ^ w) ^ (n + 1))
    (hX : ∀ l, ∑ k ∈ s, conv (dg w (A k)) (dg w (B k)) l < 2 ^ w) (l : ℕ) :
    dg w (∑ k ∈ s, A k * B k) l = ∑ k ∈ s, conv (dg w (A k)) (dg w (B k)) l := by
  have hz : ∀ k ∈ s, ∀ i, n < i → dg w (A k) i = 0 := fun k hk i hi => dg_zero_of_lt w _ (n + 1) i (hA k hk) hi
  have hz' : ∀ k ∈ s, ∀ i, n < i → dg w (B k) i = 0 := fun k hk i hi => dg_zero_of_lt w _ (n + 1) i (hB k hk) hi
  have e : ∑ k ∈ s, A k * B k = ∑ k ∈ s, val w (conv (dg w (A k)) (dg w (B k))) (2 * n + 1) := by
    refine sum_congr rfl fun k hk => ?_
    rw [← val_mul w n _ _ (hz k hk) (hz' k hk), val_dg w _ _ (hA k hk), val_dg w _ _ (hB k hk)]
  rw [e, val_sum]
  refine dg_val w _ _ hX (fun i hi => sum_eq_zero fun k hk => conv_zero _ _ n i (hz k hk) (hz' k hk) hi) l

/-- A convolution of digit sequences of length at most `n + 1` bounded by `a` and `b`. -/
theorem conv_le (f g : ℕ → ℕ) (n a b : ℕ) (hf : ∀ i, n < i → f i = 0) (hfa : ∀ i, f i ≤ a)
    (hgb : ∀ i, g i ≤ b) (l : ℕ) : conv f g l ≤ (n + 1) * (a * b) := by
  unfold conv
  calc ∑ i ∈ range (l + 1), f i * g (l - i)
      ≤ ∑ i ∈ range (n + 1), f i * g (l - i) := by
        refine sum_le_sum_of_ne_zero fun i _ h => ?_
        rw [mem_range]
        by_contra hc
        exact h (by rw [hf i (by omega), zero_mul])
    _ ≤ ∑ i ∈ range (n + 1), a * b := sum_le_sum fun i _ => Nat.mul_le_mul (hfa i) (hgb _)
    _ = (n + 1) * (a * b) := by rw [sum_const, card_range, smul_eq_mul]

/-! ### Bounding all digits with one `land` -/

/-- Bits `b … w - 1` of each of the first `n` digits. -/
def hm (w b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 ^ w * hm w b n + 2 ^ b * (2 ^ (w - b) - 1)

theorem top_lt (w b : ℕ) (hb : b ≤ w) : 2 ^ b * (2 ^ (w - b) - 1) < 2 ^ w := by
  have h1 : 1 ≤ 2 ^ (w - b) := Nat.one_le_two_pow
  have h2 : 0 < 2 ^ b := by positivity
  calc 2 ^ b * (2 ^ (w - b) - 1) < 2 ^ b * 2 ^ (w - b) := Nat.mul_lt_mul_of_pos_left (by omega) h2
    _ = 2 ^ w := by rw [← pow_add, Nat.add_sub_cancel' hb]

theorem testBit_top (w b i : ℕ) (h1 : b ≤ i) (h2 : i < w) : (2 ^ b * (2 ^ (w - b) - 1)).testBit i = true := by
  have := Nat.testBit_two_pow_mul_add (2 ^ (w - b) - 1) (b := 0) (i := b) (by positivity) i
  rw [add_zero] at this
  rw [this, if_neg (by omega), Nat.testBit_two_pow_sub_one]
  simp only [decide_eq_true_eq]
  omega

theorem testBit_hm (w b : ℕ) (hb : b ≤ w) (n : ℕ) : ∀ l, l < n → ∀ i, b ≤ i → i < w →
    (hm w b n).testBit (w * l + i) = true := by
  induction n with
  | zero => intro l hl; omega
  | succ n ih =>
    intro l hl i h1 h2
    rw [hm, Nat.testBit_two_pow_mul_add _ (top_lt w b hb)]
    cases l with
    | zero => rw [if_pos (by omega)]; simpa using testBit_top w b i h1 h2
    | succ l =>
      rw [if_neg (by rw [Nat.mul_succ]; omega)]
      have : w * (l + 1) + i - w = w * l + i := by rw [Nat.mul_succ]; omega
      rw [this]
      exact ih l (by omega) i h1 h2

/-- **One `land` bounds every digit.** -/
theorem dg_lt_of_land (w b : ℕ) (hb : b ≤ w) (N n : ℕ) (hN : N < (2 ^ w) ^ n) (h : N &&& hm w b n = 0)
    (l : ℕ) : dg w N l < 2 ^ b := by
  by_cases hl : n ≤ l
  · rw [dg_zero_of_lt w N n l hN hl]; positivity
  · apply Nat.lt_pow_two_of_testBit
    intro i hi
    unfold dg
    rw [← pow_mul, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    by_cases hw : i < w
    · have hb' := testBit_hm w b hb n l (by omega) i hi hw
      have := congrArg (fun x => x.testBit (w * l + i)) h
      simp only [Nat.testBit_land, Nat.zero_testBit] at this
      rw [hb', Bool.and_true] at this
      rw [add_comm i, this, Bool.and_false]
    · simp [hw]

/-- Adding numbers whose digits are below `2^(w-1)`: no carry. -/
theorem dg_add (w n : ℕ) (hw : 0 < w) (A R : ℕ) (hA : A < (2 ^ w) ^ n) (hR : R < (2 ^ w) ^ n)
    (hdA : ∀ l, dg w A l < 2 ^ (w - 1)) (hdR : ∀ l, dg w R l < 2 ^ (w - 1)) (l : ℕ) :
    dg w (A + R) l = dg w A l + dg w R l := by
  have e : A + R = val w (fun l => dg w A l + dg w R l) n := by
    conv_lhs => rw [← val_dg w n A hA, ← val_dg w n R hR]
    unfold val
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [add_mul]
  have h2 : 2 ^ (w - 1) + 2 ^ (w - 1) = 2 ^ w := by
    rw [← two_mul, ← pow_succ', Nat.sub_add_cancel hw]
  rw [e]
  refine dg_val w _ n (fun i => by have := hdA i; have := hdR i; omega) (fun i hi => ?_) l
  rw [dg_zero_of_lt w A n i hA hi, dg_zero_of_lt w R n i hR hi]

/-- Multiplying a number by a constant that keeps every digit below `2^w`: no carry. -/
theorem dg_mul_const (w n : ℕ) (T c : ℕ) (hT : T < (2 ^ w) ^ n) (hc : ∀ l, dg w T l * c < 2 ^ w)
    (l : ℕ) : dg w (T * c) l = dg w T l * c := by
  have e : T * c = val w (fun l => dg w T l * c) n := by
    conv_lhs => rw [← val_dg w n T hT]
    unfold val
    rw [sum_mul]
    exact sum_congr rfl fun i _ => by ring
  rw [e]
  exact dg_val w _ n hc (fun i hi => by rw [dg_zero_of_lt w T n i hT hi, zero_mul]) l

/-- **The rounding check.**  `T * c` dominates `E` digit by digit when `E ≤ T * c`, both have at
most `n` digits, the digits of `E` and of `T * c` are below `2^(w-1)` and `2^w`, and the difference
has no digit with bit `w - 1` set. -/
theorem dg_le_of_round (w n : ℕ) (hw : 0 < w) (E T c : ℕ) (hE : E < (2 ^ w) ^ n)
    (hTc : T * c < (2 ^ w) ^ n) (hdE : ∀ l, dg w E l < 2 ^ (w - 1)) (hT : T < (2 ^ w) ^ n)
    (hc : ∀ l, dg w T l * c < 2 ^ w) (hle : E ≤ T * c) (hR : (T * c - E) &&& hm w (w - 1) n = 0)
    (l : ℕ) : dg w E l ≤ dg w T l * c := by
  have hRn : T * c - E < (2 ^ w) ^ n := lt_of_le_of_lt (Nat.sub_le _ _) hTc
  have hdR := dg_lt_of_land w (w - 1) (Nat.sub_le _ _) _ n hRn hR
  have e := dg_add w n hw E (T * c - E) hE hRn hdE hdR l
  rw [Nat.add_sub_cancel' hle, dg_mul_const w n T c hT hc] at e
  omega

#print axioms dg_sum_mul
#print axioms dg_lt_of_land
#print axioms dg_le_of_round

end Uniform2754.IncompleteCells
