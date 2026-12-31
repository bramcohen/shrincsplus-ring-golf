import HonestCostTransfer

/-! Fixed-point signing rate bounds and the fifteen continuation quotes.
See docs/reduction/SignSheetPort2752.md. -/
namespace Uniform2752.SignPriceCore
open ShrincsGolf Alias29.Contest
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
set_option exponentiation.threshold 500000

/-- Dyadic rounding scale `2^256` matching `SignerPriceCheck2752.py`. -/
def S256 : ℕ := 2 ^ 256

theorem S256_pos : 0 < S256 := by
  unfold S256
  positivity

/-- Natural-number upward integer division `⌈a / d⌉`. -/
def ceilDiv (a d : ℕ) : ℕ := (a + d - 1) / d

theorem le_mul_ceilDiv (a : ℕ) {d : ℕ} (hd : 0 < d) : a ≤ d * ceilDiv a d := by
  unfold ceilDiv
  have h1 : a + d - 1 = d * ((a + d - 1) / d) + (a + d - 1) % d := (Nat.div_add_mod _ _).symm
  have h2 : (a + d - 1) % d < d := Nat.mod_lt _ hd
  omega

theorem div_le_ceilDiv {a d : ℕ} (hd : 0 < d) : (a : ℚ) / (d : ℚ) ≤ (ceilDiv a d : ℚ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hd), mul_comm]
  exact_mod_cast le_mul_ceilDiv a hd

/-- Upward `2^256`-scaled numerator `⌈(num / den) · 2^256⌉`. -/
def ceilScaled (num den : ℕ) : ℕ := ceilDiv (num * S256) den

theorem rat_le_ceilScaled {num den : ℕ} (hd : 0 < den) :
    (num : ℚ) / (den : ℚ) ≤ (ceilScaled num den : ℚ) / (S256 : ℚ) := by
  have hS : (0 : ℚ) < (S256 : ℚ) := Nat.cast_pos.mpr S256_pos
  rw [le_div_iff₀ hS, div_mul_eq_mul_div]
  unfold ceilScaled
  rw [← Nat.cast_mul]
  exact div_le_ceilDiv hd

/-- Upward `2^256`-scaled dyadic product `⌈(a · b) / 2^256⌉`. -/
def mulCeil (a b : ℕ) : ℕ := ceilDiv (a * b) S256

theorem mul_div_le_mulCeil (a b : ℕ) :
    ((a : ℚ) / (S256 : ℚ)) * ((b : ℚ) / (S256 : ℚ)) ≤ (mulCeil a b : ℚ) / (S256 : ℚ) := by
  have hS : (0 : ℚ) < (S256 : ℚ) := Nat.cast_pos.mpr S256_pos
  rw [div_mul_div_comm, le_div_iff₀ hS, div_mul_eq_mul_div,
    mul_div_mul_right _ _ (ne_of_gt hS), ← Nat.cast_mul]
  unfold mulCeil
  exact div_le_ceilDiv S256_pos

/-- Fuel-bounded dyadic binary squaring loop after iteration 0. -/
def powerLoop : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, y => y
  | fuel + 1, x, n, y =>
    if n = 0 then y
    else
      let y' := if n % 2 = 1 then mulCeil y x else y
      let x' := mulCeil x x
      powerLoop fuel x' (n / 2) y'

theorem powerLoop_bound :
    ∀ (fuel x n y : ℕ) {q yq : ℚ},
      0 ≤ q → 0 ≤ yq →
      q ≤ (x : ℚ) / (S256 : ℚ) →
      yq ≤ (y : ℚ) / (S256 : ℚ) →
      n < 2 ^ fuel →
      yq * q ^ n ≤ (powerLoop fuel x n y : ℚ) / (S256 : ℚ)
  | 0, _, n, _, _, _, _, _, _, hyy, hn => by
    have hn0 : n = 0 := Nat.lt_one_iff.mp hn
    subst hn0
    simpa [powerLoop] using hyy
  | fuel + 1, x, n, y, q, yq, hq0, hy0, hqx, hyy, hn => by
    dsimp only [powerLoop]
    by_cases hn0 : n = 0
    · subst hn0
      simpa using hyy
    · rw [if_neg hn0]
      have hndiv : n / 2 < 2 ^ fuel := by
        rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
        simpa only [pow_succ] using hn
      have hxq0 : 0 ≤ (x : ℚ) / (S256 : ℚ) := by positivity
      have hyq0 : 0 ≤ (y : ℚ) / (S256 : ℚ) := by positivity
      have hqq0 : 0 ≤ q * q := mul_nonneg hq0 hq0
      have hqqx : q * q ≤ (mulCeil x x : ℚ) / (S256 : ℚ) :=
        (mul_le_mul hqx hqx hq0 hxq0).trans (mul_div_le_mulCeil x x)
      by_cases hpar : n % 2 = 1
      · rw [if_pos hpar]
        have hyqx : yq * q ≤ (mulCeil y x : ℚ) / (S256 : ℚ) :=
          (mul_le_mul hyy hqx hq0 hyq0).trans (mul_div_le_mulCeil y x)
        have ih := powerLoop_bound fuel (mulCeil x x) (n / 2) (mulCeil y x)
          hqq0 (mul_nonneg hy0 hq0) hqqx hyqx hndiv
        have heq : yq * q ^ n = (yq * q) * (q * q) ^ (n / 2) := by
          have hmod : 2 * (n / 2) + 1 = n := by omega
          conv_lhs => rw [← hmod]
          rw [pow_succ, pow_mul, sq]
          ring
        rwa [heq]
      · rw [if_neg hpar]
        have ih := powerLoop_bound fuel (mulCeil x x) (n / 2) y hqq0 hy0 hqqx hyy hndiv
        have heq : yq * q ^ n = yq * (q * q) ^ (n / 2) := by
          have hmod : 2 * (n / 2) = n := by omega
          conv_lhs => rw [← hmod]
          rw [pow_mul, sq]
        rwa [heq]

/-- Bit-exact `2^256`-scaled numerator of `power(num / den, n)` from `SignerPriceCheck2752.py`. -/
def powerNat (num den n : ℕ) : ℕ :=
  if n = 0 then S256
  else
    let y0 := if n % 2 = 1 then ceilScaled num den else S256
    let x0 := ceilScaled (num * num) (den * den)
    powerLoop 32 x0 (n / 2) y0

/-- Exact rational value `power(num / den, n) = powerNat num den n / 2^256`. -/
def powerQ (num den n : ℕ) : ℚ := (powerNat num den n : ℚ) / (S256 : ℚ)

theorem powerQ_nonneg (num den n : ℕ) : 0 ≤ powerQ num den n := by
  unfold powerQ
  positivity

/-- Soundness of `powerQ`: for any `0 < den` and `n < 2^33`, `(num / den)^n ≤ powerQ num den n`. -/
theorem pow_le_powerQ {num den n : ℕ} (hd : 0 < den) (hn : n < 2 ^ 33) :
    ((num : ℚ) / (den : ℚ)) ^ n ≤ powerQ num den n := by
  have hS : (0 : ℚ) < (S256 : ℚ) := Nat.cast_pos.mpr S256_pos
  unfold powerQ powerNat
  by_cases hn0 : n = 0
  · subst hn0
    simp [ne_of_gt hS]
  · rw [if_neg hn0]
    let q : ℚ := (num : ℚ) / (den : ℚ)
    have hq0 : 0 ≤ q := by positivity
    have hndiv : n / 2 < 2 ^ 32 := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
      simpa only [show (2 : ℕ) ^ 33 = 2 ^ 32 * 2 by norm_num] using hn
    have hqq : q * q = ((num * num : ℕ) : ℚ) / ((den * den : ℕ) : ℚ) := by
      dsimp only [q]
      push_cast
      exact div_mul_div_comm _ _ _ _
    have hx0 : q * q ≤ (ceilScaled (num * num) (den * den) : ℚ) / (S256 : ℚ) := by
      rw [hqq]
      exact rat_le_ceilScaled (Nat.mul_pos hd hd)
    by_cases hpar : n % 2 = 1
    · simp only [hpar, ↓reduceIte]
      have hy0 : q ≤ (ceilScaled num den : ℚ) / (S256 : ℚ) := rat_le_ceilScaled hd
      have ih := powerLoop_bound 32 (ceilScaled (num * num) (den * den)) (n / 2)
        (ceilScaled num den) (mul_nonneg hq0 hq0) hq0 hx0 hy0 hndiv
      have heq : q ^ n = q * (q * q) ^ (n / 2) := by
        have hmod : 2 * (n / 2) + 1 = n := by omega
        conv_lhs => rw [← hmod]
        rw [pow_succ, pow_mul, sq, mul_comm]
      exact heq.symm ▸ ih
    · simp only [hpar, ↓reduceIte]
      have hy0 : (1 : ℚ) ≤ (S256 : ℚ) / (S256 : ℚ) := by rw [div_self (ne_of_gt hS)]
      have ih := powerLoop_bound 32 (ceilScaled (num * num) (den * den)) (n / 2)
        S256 (mul_nonneg hq0 hq0) zero_le_one hx0 hy0 hndiv
      have heq : q ^ n = 1 * (q * q) ^ (n / 2) := by
        have hmod : 2 * (n / 2) = n := by omega
        conv_lhs => rw [← hmod]
        rw [pow_mul, sq, one_mul]
      exact heq.symm ▸ ih

/-- Rational per-block rate `u = 1 + 29613841 / 10^13` of `SignerPriceCheck2752.md`. -/
def rateNum : ℕ := 10 ^ 13 + 29613841
def rateDen : ℕ := 10 ^ 13
def rate15 : ℚ := (rateNum : ℚ) / (rateDen : ℚ)

/-- Dyadic upper price `price(blocks) = power(rate15, blocks)`. -/
def priceQ (blocks : ℕ) : ℚ := powerQ rateNum rateDen blocks

theorem rate15_pow_le_priceQ {n : ℕ} (hn : n < 2 ^ 33) : rate15 ^ n ≤ priceQ n :=
  pow_le_powerQ (by unfold rateDen; positivity) hn

/-- Kernel check `power(1 / rate15, 3744996) * 65536 < 1` (`StepCensus 7.8.4.4`). -/
theorem inv_rate15_pow_check : powerNat rateDen rateNum 3744996 * 65536 < S256 := by
  decide +kernel

theorem two_pow_16_lt_rate15_pow_rat : (2 : ℚ) ^ 16 < rate15 ^ 3744996 := by
  have hS : (0 : ℚ) < (S256 : ℚ) := Nat.cast_pos.mpr S256_pos
  have hchk : (powerNat rateDen rateNum 3744996 : ℚ) * 65536 < (S256 : ℚ) := by
    exact_mod_cast inv_rate15_pow_check
  have hdiv : powerQ rateDen rateNum 3744996 * 65536 < 1 := by
    unfold powerQ
    rw [div_mul_eq_mul_div, div_lt_one hS]
    exact hchk
  have hpow : ((rateDen : ℚ) / (rateNum : ℚ)) ^ 3744996 ≤ powerQ rateDen rateNum 3744996 :=
    pow_le_powerQ (by unfold rateNum; positivity) (by norm_num)
  have hlt : ((rateDen : ℚ) / (rateNum : ℚ)) ^ 3744996 * 65536 < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hpow (by norm_num)) hdiv
  have hrpos : (0 : ℚ) < rate15 ^ 3744996 := by
    unfold rate15 rateNum rateDen
    positivity
  have hbase : ((rateDen : ℚ) / (rateNum : ℚ)) * rate15 = 1 := by
    unfold rate15 rateNum rateDen
    norm_num
  have hinv : ((rateDen : ℚ) / (rateNum : ℚ)) ^ 3744996 * rate15 ^ 3744996 = 1 := by
    rw [← mul_pow, hbase, one_pow]
  have hmul := mul_lt_mul_of_pos_right hlt hrpos
  rw [one_mul, mul_right_comm, hinv, one_mul] at hmul
  simpa only [show (65536 : ℚ) = (2 : ℚ) ^ 16 by norm_num] using hmul

/-- Real-valued rate domination (`StepCensus 7.8.4.4`):
`blockRate BUDGET_SIGN = 2^(16 / 3744996) < 1 + 29613841 / 10^13 = rate15`. -/
theorem blockRate_lt_rate15 : blockRate BUDGET_SIGN < (rate15 : ℝ) := by
  have hpow : (2 : ℝ) ^ 16 < (rate15 : ℝ) ^ 3744996 := by
    simpa only [Rat.cast_pow, Rat.cast_ofNat] using
      (Rat.cast_lt (K := ℝ)).mpr two_pow_16_lt_rate15_pow_rat
  have hb0 : blockRate BUDGET_SIGN ^ BUDGET_SIGN = (2 : ℝ) ^ 16 := by
    rw [blockRate, ← Real.rpow_mul_natCast (by norm_num),
      div_mul_cancel₀ _ (by norm_num [BUDGET_SIGN])]
    norm_num
  have hb : blockRate BUDGET_SIGN ^ 3744996 = (2 : ℝ) ^ 16 := by
    simpa only [show BUDGET_SIGN = 3744996 from rfl] using hb0
  have hlt : blockRate BUDGET_SIGN ^ 3744996 < (rate15 : ℝ) ^ 3744996 := by
    rw [hb]
    exact hpow
  have hr0 : (0 : ℝ) ≤ (rate15 : ℝ) := by
    unfold rate15 rateNum rateDen
    positivity
  exact lt_of_not_ge fun hge =>
    (not_le_of_gt hlt) (pow_le_pow_left₀ hr0 hge 3744996)

/-- Table-free real-valued power certificate: `blockRate BUDGET_SIGN ^ n ≤ priceQ n` over `ℝ`. -/
theorem blockRate_pow_le_priceQ {n : ℕ} (hn : n < 2 ^ 33) :
    blockRate BUDGET_SIGN ^ n ≤ (priceQ n : ℝ) := by
  have h1 : blockRate BUDGET_SIGN ^ n ≤ (rate15 : ℝ) ^ n :=
    pow_le_pow_left₀ (zero_le_one.trans (blockRate_one _)) (le_of_lt blockRate_lt_rate15) n
  have h2 : ((rate15 : ℚ) ^ n : ℝ) ≤ (priceQ n : ℝ) := by
    exact_mod_cast rate15_pow_le_priceQ hn
  simpa only [Rat.cast_pow] using h1.trans h2

/-- Exact 15-payment continuation quotes in millionths (`SignerPriceCheck2752.md`, `154`-block tail). -/
def quotes15 : Fin 15 → ℕ
  | ⟨0, _⟩ => 20323937922
  | ⟨1, _⟩ => 25301954529
  | ⟨2, _⟩ => 30318801046
  | ⟨3, _⟩ => 35374933715
  | ⟨4, _⟩ => 40470815954
  | ⟨5, _⟩ => 45606918501
  | ⟨6, _⟩ => 50783719560
  | ⟨7, _⟩ => 56001704947
  | ⟨8, _⟩ => 61261368244
  | ⟨9, _⟩ => 66563210954
  | ⟨10, _⟩ => 71907742662
  | ⟨11, _⟩ => 77295481138
  | ⟨12, _⟩ => 82726939794
  | ⟨13, _⟩ => 88199966351
  | ⟨14, _⟩ => 93187057959

#print axioms S256_pos
#print axioms le_mul_ceilDiv
#print axioms div_le_ceilDiv
#print axioms rat_le_ceilScaled
#print axioms mul_div_le_mulCeil
#print axioms powerLoop_bound
#print axioms powerQ_nonneg
#print axioms pow_le_powerQ
#print axioms rate15_pow_le_priceQ
#print axioms inv_rate15_pow_check
#print axioms two_pow_16_lt_rate15_pow_rat
#print axioms blockRate_lt_rate15
#print axioms blockRate_pow_le_priceQ
end
end Uniform2752.SignPriceCore
