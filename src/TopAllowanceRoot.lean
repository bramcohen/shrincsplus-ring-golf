import TopAllowance

/-! Sum the two HT3 child prices against the tail of the actual
alternating root scan. Each complete round reads one entry per side.
The table accounts for the price increments, with the initial level
charged separately. All operations during the sum use integers. -/
namespace Uniform2752.Top.Allowance
open RootRead ShrincsGolf Finset BigOperators ShrincsGolfCandidate.Match
open Uniform2753.CountScreen.Rates (powUpper pow_le_upper)
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 700000

/-- Scale 2^192. The three factors account for the reads and for
one child on each side. The zero-round term is present even when the
sheets charge a positive price for zero demand. -/
def rowBill (L R : Sheet) (n r : ℕ) := r * (cost L n * cost R n)

/-- At step i, r bounds z^(2i) in units of 2⁻⁶⁴ and w is row i.
The extra factor from the tail makes the sum's scale 2^256. -/
def increments (L R : Sheet) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | k+1, i, r, w =>
    let u := up r once
    let v := rowBill L R (i+1) u
    (v-w)*tail i + increments L R k (i+1) u v

def rootTotal (L R : Sheet) :=
  let w := rowBill L R 0 scale
  w*scale + increments L R size 0 scale w

/-- Lower approximation of z^412 in units of 2⁻⁶⁴. -/
def credit := 18661225086720000000

/-- Rounded up from the two child sheets after dividing by the prepaid factor. -/
def numerator := 27403783157529346291

def rootFits (L R : Sheet) : Prop :=
  rootTotal L R ≤ credit * numerator * scale^2

private def factor : ℕ → ℕ
  | 0 => scale
  | i+1 => up (factor i) once

private def bill (L R : Sheet) (n : ℕ) := rowBill L R n (factor n)

private theorem factor_mono : Monotone factor := by
  apply monotone_nat_of_le_succ
  intro n
  rw [factor, up]
  exact le_trans ((Nat.le_div_iff_mul_le (by decide : 0 < scale)).mpr
    (Nat.mul_le_mul_left _ (by decide : scale ≤ once))) (Nat.le_succ _)

private theorem factor_ge (n : ℕ) :
    z^(2*n) ≤ (factor n:ℝ)/scale := by
  have hs := positive
  induction n with
  | zero => rw [factor, Nat.mul_zero, pow_zero, div_self hs.ne']
  | succ n ih =>
    rw [Nat.mul_succ, pow_add, factor]
    exact (mul_le_mul ih z_squared (sq_nonneg z) (by positivity)).trans (up_le _ _)

private theorem cost_mono (L : Sheet) : Monotone (cost L) := by
  induction L with
  | nil => exact monotone_const
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    intro i j le
    have h := Nat.add_le_add_left (Nat.mul_le_mul_left b le) a
    cases ps with
    | nil => exact h
    | cons q qs => exact min_le_min h (ih le)

private theorem bill_mono (L R : Sheet) : Monotone (bill L R) :=
  fun _ _ h => Nat.mul_le_mul (factor_mono h) (Nat.mul_le_mul (cost_mono L h) (cost_mono R h))

private theorem increments_eq (L R : Sheet) (k i : ℕ) :
    increments L R k i (factor i) (bill L R i) =
      ∑ j ∈ range k, (bill L R (i+j+1) - bill L R (i+j)) * tail (i+j) := by
  induction k generalizing i with
  | zero => simp [increments]
  | succ k ih =>
    rw [increments, sum_range_succ', ← show factor (i+1) = up (factor i) once from rfl]
    change _ + increments L R k (i+1) (factor (i+1)) (bill L R (i+1)) = _
    rw [ih, add_comm]
    simp only [Nat.add_zero, Nat.add_right_comm i 1, ← Nat.add_assoc, bill]

private theorem sum_price (L R : Sheet) :
    (𝔼 p : Lists, (bill L R (rounds p) : ℝ) / (scale:ℝ)^3) ≤
      (rootTotal L R:ℝ) / (scale:ℝ)^4 := by
  have hs := positive
  have mono (i j : ℕ) (le : i ≤ j) : (bill L R i:ℝ) / (scale:ℝ)^3 ≤
      (bill L R j:ℝ) / (scale:ℝ)^3 :=
    div_le_div_of_nonneg_right (by exact_mod_cast bill_mono L R le) (by positivity)
  refine (by_round (fun i => (bill L R i:ℝ) / (scale:ℝ)^3) (fun _ _ => mono _ _)).trans ?_
  change _ ≤ (((bill L R 0 * scale + increments L R size 0 (factor 0) (bill L R 0) : ℕ) : ℝ) /
    (scale:ℝ)^4)
  rw [increments_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_sum, add_div, sum_div]
  apply le_of_eq
  refine congrArg₂ (· + ·) ?_ ?_
  · field_simp
  · apply sum_congr rfl
    intro i _
    rw [Nat.zero_add, Nat.cast_mul, Nat.cast_sub (bill_mono L R i.le_succ)]
    field_simp

set_option exponentiation.threshold 500000 in
private theorem credit_le : (credit:ℝ)/scale ≤ z^412 := by
  have test : powUpper ((credit:ℚ)/scale) 19 BUDGET_KEYGEN ≤ 2^(16*412) := by decide +kernel
  have hz : 0 < z := zero_lt_one.trans_le one_le
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : BUDGET_KEYGEN ≠ 0),
    key_power]
  have h := (Rat.cast_le (K := ℝ)).mpr
    ((pow_le_upper _ (by positivity) _ _ (by decide : BUDGET_KEYGEN < 2^19)).trans test)
  push_cast at h
  exact h

/-- Upper bound for every pair of child sheets passing the finite test.
Pay for the possibly unused right read in the last round, and charge
the 412 first leaf hashes here for comparison to the fixed prefix. -/
theorem root_price {L R : Sheet} (ok : rootFits L R) :
    (𝔼 p : Lists, z ^ used p * (value L ((used p+1)/2) * value R (used p/2))) ≤
      z^412 * ((numerator:ℝ)/scale) := by
  have hs := positive
  have hz := zero_le_one.trans one_le
  refine le_trans ?_ ((sum_price L R).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right credit_le (by positivity : 0 ≤ (numerator:ℝ)/scale))))
  · refine ex_le_ex fun p => ?_
    have h := (pow_le_pow_right₀ one_le (show used p ≤ 2*rounds p by unfold rounds; omega)).trans
      (factor_ge (rounds p))
    have hr : value R (used p/2) ≤ value R (rounds p) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr
        (cost_mono R (by unfold rounds; omega))) hs.le
    unfold value at hr ⊢
    have hl : (0:ℝ) ≤ (cost L (rounds p):ℝ)/scale := div_nonneg (Nat.cast_nonneg _) hs.le
    have h' := mul_le_mul h (mul_le_mul_of_nonneg_left hr hl)
      (mul_nonneg hl (div_nonneg (Nat.cast_nonneg _) hs.le)) (div_nonneg (Nat.cast_nonneg _) hs.le)
    refine h'.trans_eq ?_
    unfold bill rowBill
    rw [Nat.cast_mul, Nat.cast_mul]
    ring
  · have hh : (rootTotal L R:ℝ) ≤ (credit:ℝ) * numerator * (scale:ℝ)^2 := by
      unfold rootFits at ok
      exact_mod_cast ok
    refine (div_le_div_of_nonneg_right hh (by positivity : 0 ≤ (scale:ℝ)^4)).trans_eq ?_
    field_simp

#print axioms root_price
end Uniform2752.Top.Allowance
