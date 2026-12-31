import HonestCostTransfer
import Uniform2752ScreenCensus

/-!
# Real-Valued 15-Level All-Stage Surcharge Signing Sheet (`StepCensus2752` `7.8.4` & `7.8.4.1..6`)

Formalizes the audited 15-payment signing budget calculation of
`docs/reduction/SignerPriceCheck2752.md` and `docs/reduction/SignerReplayPrice2752.md`, and
connects it directly to the real-valued (`ℝ`) unnormalized scan-averaging interface of
`SignLogCapMomentFlow2752` / `SignLogCapMomentSteps2752` (`Alias29.Contest.blockRate BUDGET_SIGN`)
using **zero** generated table modules (`tables/EXCLUDED.csv` free, so CI `lean-smoke` and
`tools/build.py` verify every theorem directly):

1. **Table-free `2^256` dyadic upward power bound & `ℝ` rate bridge (`7.8.4.4`):**
   - `powerNat` / `powerQ` implements the exact `2^256`-scaled upward binary squaring loop of
     `SignerPriceCheck2752.py`, with soundness `pow_le_powerQ : ((num : ℚ) / den) ^ n ≤ powerQ num den n`.
   - `inv_rate15_pow_check` (`by decide +kernel`) certifies `power(1 / rate15, 3744996) * 65536 < 1`
     for `rate15 = 1 + 29613841 / 10^13`, lifting over `ℝ` to
     `blockRate_lt_rate15 : blockRate BUDGET_SIGN < (rate15 : ℝ)` and
     `blockRate_pow_le_priceQ : blockRate BUDGET_SIGN ^ n ≤ (priceQ n : ℝ)`.

2. **Owner whole-cache slack, width ratio, and 4-stage census surcharge bounds (`7.8.4.1`, `7.8.4.5`):**
   - Reads the kernel-verified screened census `Uniform2752.CountScreen.data 0..3` directly from
     `Uniform2752ScreenCensus`.
   - Certifies `5 * priceQ (widthBlocks w) ≤ 6 * widthPrice` (`max_widthPrice_le_six_fifths`,
     lifting over `ℝ` to `blockRate_width_le_six_fifths`), the three whole-cache slacks
     `[10680, 12656, 16316]` (`wholeCacheSlack_ok`), and all four geometric retry multiplier,
     bucket-overflow, 14-veto, and old/new offer failure inequalities (`stage_surcharge_ok`,
     `geometric_retry_le_multiplier`).

3. **Real-valued 15-level `Sheet`, `10⁻⁶` tightness, and scan martingale (`7.8.4`, `7.8.4.2`, `7.8.4.3`, `7.8.4.5`):**
   - Defines `Level := Fin 15` and `Sheet` matching `SignLogCapMomentFlow2752.Sheet` field-for-field
     (`value`, `skip`, `shared`, `owner`, `gain`, `loss`, `nonneg`, `start : value 0 ≤ 20324`, `step`),
     together with `Trace`, `StageLaws`, `Replay`, `OwnerCost`, `live_bound`, `one_scan`, and `scans`.
   - Instantiates `sheet15 : Sheet` over `ℝ` at the 15 exact millionths quotes
     `20323937922 .. 93187057959`, proves **1-millionth tightness** at every level `j : Fin 15`
     (`sheet15_tight_millionth`), and proves the real-valued terminal signing moment bound
     `blockRate BUDGET_SIGN ^ 395261 * sheet15.value 0 ≤ 65517501596 / 10^6 < (2 : ℝ) ^ 16`
     (`sheet15_terminal_moment_real`).

4. **Uniform additive per-payment block margin (`7.8.4.6`):**
   - Certifies full 15-level real-valued sheets at zero terminal tail with `+154` extra blocks on
     every paid attempt (`sheet15_extra154 : Sheet`, `V₀ = 20323.951537 ≤ 20324`, moment
     `≤ 65517.545486 < 2^16`) and the `+248` moment boundary (`V₀ = 20329.618213`, moment
     `≤ 65535.812933 < 2^16`).
-/
set_option autoImplicit false

namespace Uniform2752.SignSheet15
open ShrincsGolf Alias29.Contest Uniform2752.CountScreen
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
set_option exponentiation.threshold 500000

/-! ### 1. Dyadic `2^256` upward binary exponentiation (`7.8.4.4`) -/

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

/-! ### 2. Width, whole-cache, and 4-stage screened census surcharge bounds (`7.8.4.1`, `7.8.4.5`) -/

/-- Acceptance probability `α` at `K = 5713` (`2^81 · 39 · 135 · 255^15 · 16773 · 5713 / 2^256`). -/
def accept2752 : ℚ :=
  ((2 ^ 81 * 39 * 135 * 255 ^ 15 * 16773 * 5713 : ℕ) : ℚ) / (S256 : ℚ)

/-- Width law `ρ` for `w ∈ {16, 32, 64}`. -/
def widthWeight : Fin 3 → ℚ
  | ⟨0, _⟩ => 745 / 1044
  | ⟨1, _⟩ => 943 / 3393
  | ⟨2, _⟩ => 115 / 13572

theorem widthWeight_sum : ∑ w : Fin 3, widthWeight w = 1 := by
  decide +kernel

/-- Ordinary owner block counts (`Uniform2752StrictSheet.strict2752.ws` rows `1..3`). -/
def widthBlocks : Fin 3 → ℕ
  | ⟨0, _⟩ => 811372
  | ⟨1, _⟩ => 828683
  | ⟨2, _⟩ => 852862

/-- Mean width price `z = ∑_w ρ_w · price(widthBlocks w)`. -/
def widthPrice : ℚ := ∑ w : Fin 3, widthWeight w * priceQ (widthBlocks w)

/-- Kernel check `5 · max_w price(widthBlocks w) ≤ 6 · widthPrice` (`SignerReplayPrice2752.md`). -/
theorem max_widthPrice_le_six_fifths :
    ∀ w : Fin 3, 5 * priceQ (widthBlocks w) ≤ 6 * widthPrice := by
  decide +kernel

theorem blockRate_width_le_six_fifths (w : Fin 3) :
    blockRate BUDGET_SIGN ^ widthBlocks w ≤ (6 / 5 : ℝ) * (widthPrice : ℝ) := by
  have hw : widthBlocks w < 2 ^ 33 := by
    fin_cases w <;> decide
  have h1 := blockRate_pow_le_priceQ hw
  have h2 : (priceQ (widthBlocks w) : ℝ) ≤ (6 / 5 : ℝ) * (widthPrice : ℝ) := by
    have hq : priceQ (widthBlocks w) ≤ (6 / 5 : ℚ) * widthPrice := by
      linarith [max_widthPrice_le_six_fifths w]
    simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hq
  exact h1.trans h2

/-- Whole-cache single-production owner slack check for widths `16, 32, 64`
(`SignerPriceCheck2752.md` §Owner bound at a fixed prefix). -/
def wholeCacheSpec : Fin 3 → ℕ × ℕ × List ℕ × ℕ × ℕ
  | ⟨0, _⟩ => (16, 25, [12250, 2640, 1250, 616], 780143, 10680)
  | ⟨1, _⟩ => (32, 17, [12250, 2640, 1250, 162, 274], 793974, 12656)
  | ⟨2, _⟩ => (64, 15, [12250, 2640, 1250, 162, 77, 211], 807293, 16316)

def slotSum : ℕ → List ℕ → ℕ
  | _, [] => 0
  | d, c :: cs => c * (2 ^ (d + 1)) + slotSum (d + 1) cs

theorem wholeCacheSlack_ok :
    ∀ idx : Fin 3,
      let (w, k, limits, fixed, expectedSlack) := wholeCacheSpec idx
      let slots := slotSum 0 limits
      let menu := 8 * w * (2 * k + 20)
      let firstList := fixed + 97 + slots + menu + 1150000
      let bank := 8 * ((0x100000 - 0x80000) / 64)
      let uniform := fixed + 97 + slots + bank + 1150000
      bank = 65536 ∧
      firstList ≤ widthBlocks idx + 1250000 ∧
      uniform ≤ widthBlocks idx + 1250000 ∧
      widthBlocks idx + 1250000 - uniform = expectedSlack := by
  decide +kernel

/-- Shared stratum masses `m_0, m_1, m_2` (`Uniform2752PhysSheet.mStrat`). -/
def sharedMass : Fin 3 → ℚ
  | ⟨0, _⟩ => 36 / (2160 * 4992 * 512)
  | ⟨1, _⟩ => 6 / (2160 * 512)
  | ⟨2, _⟩ => 6 / 2160

/-- Stage offer limits (`FSOwnerRedesign2752` / `SignerPriceCheck2752.md`). -/
def stageLimit : Fin 4 → ℕ
  | ⟨0, _⟩ => 1150000
  | ⟨1, _⟩ => 1100000
  | ⟨2, _⟩ => 1090041
  | ⟨3, _⟩ => 1328199

def stageMod : Fin 4 → ℕ
  | ⟨0, _⟩ => 128
  | ⟨1, _⟩ => 124
  | ⟨2, _⟩ => 78
  | ⟨3, _⟩ => 90

def stageCap : Fin 4 → ℕ
  | ⟨0, _⟩ => 12250
  | ⟨1, _⟩ => 11800
  | ⟨2, _⟩ => 9270
  | ⟨3, _⟩ => 10988

def stageBadBits : Fin 4 → ℕ
  | ⟨0, _⟩ => 19
  | ⟨1, _⟩ => 23
  | ⟨2, _⟩ => 28
  | ⟨3, _⟩ => 34

def stageLoss : Fin 4 → ℚ
  | ⟨0, _⟩ => 39 / 2 ^ 36 + 1 / 2 ^ 79
  | ⟨1, _⟩ => 1 / 2 ^ 33 + 1 / 2 ^ 85
  | ⟨2, _⟩ => 1 / 2 ^ 38 + 1 / 2 ^ 86
  | ⟨3, _⟩ => 1 / 2 ^ 44 + 1 / 2 ^ 86

def ordinaryPrice : Fin 4 → ℚ
  | ⟨0, _⟩ => widthPrice
  | ⟨1, _⟩ => priceQ 616738
  | ⟨2, _⟩ => priceQ 970458
  | ⟨3, _⟩ => priceQ 617736

def hardPrice : Fin 4 → ℚ
  | ⟨0, _⟩ => widthPrice * priceQ 1250000
  | ⟨1, _⟩ => priceQ 1870411
  | ⟨2, _⟩ => priceQ 2210765
  | ⟨3, _⟩ => priceQ 2100739

/-- Screened per-offer hit probability `x_i = (⌊2^24 / 131⌋ · screened_i) / 2^144` from
`Uniform2752.CountScreen.data`. -/
def k131 : ℕ := 2 ^ 24 / 131

def stageHitNum (i : Fin 4) : ℕ := k131 * (CountScreen.data i.val).screened
def stageHitDen : ℕ := 2 ^ 144
def stageHitQ (i : Fin 4) : ℚ := (stageHitNum i : ℚ) / (stageHitDen : ℚ)

def stageBucketQ (i : Fin 4) : ℚ :=
  let m := stageMod i
  let num := (m + 1) * (2 ^ 120) + m
  let den := m * (2 ^ 120)
  (2 * m : ℚ) * powerQ num den (stageCap i) / (2 ^ 257 : ℚ)

def stageVetoQ (i : Fin 4) : ℚ :=
  let d := CountScreen.data i.val
  ((ceilDiv ((d.nx - d.screened) * 10 ^ 7) d.nx : ℚ) / 10 ^ 7) ^ 14

def stageBadQ (i : Fin 4) : ℚ := 1 / (2 ^ stageBadBits i : ℚ)

def stageBaseQ (i : Fin 4) : ℚ := stageLoss i + stageBucketQ i + stageVetoQ i

def stageFailQ (i : Fin 4) : ℚ :=
  stageBaseQ i +
    powerQ (stageHitDen - stageHitNum i) stageHitDen (stageLimit i) +
    if i.val < 2 then stageBadQ i / 8192 else 0

/-- All-stage surcharge success factor `A_i` (`SignerPriceCheck2752.md`). -/
def stageA (i : Fin 4) : ℚ :=
  ordinaryPrice i * ((CountScreen.data i.val).multiplier : ℚ) / 10 ^ 10 +
    hardPrice i * stageBadQ i

/-- All-stage surcharge failure factor `f_i` (`SignerPriceCheck2752.md`). -/
def stageF (i : Fin 4) : ℚ :=
  hardPrice i * (if i.val < 2 then stageFailQ i else stageBadQ i + stageVetoQ i)

/-- Kernel verification of all four stage census, geometric-multiplier, and failure inequalities
against `Uniform2752.CountScreen.data` (`StepCensus 7.8.4.1`, `7.8.4.5`). -/
theorem stage_surcharge_ok :
    ∀ i : Fin 4,
      let d := CountScreen.data i.val
      let x := stageHitQ i
      0 < d.screened ∧ d.screened < d.ns ∧ d.ns < d.nx ∧
      k131 * d.nx * d.carries ≤ stageHitDen ∧
      stageHitNum i < stageHitDen ∧
      rate15 * (1 - x) < 1 ∧
      rate15 * x ≤ ((d.multiplier : ℚ) / 10 ^ 10) * (1 - rate15 * (1 - x)) ∧
      stageBaseQ i + powerQ (stageHitDen - stageHitNum i) stageHitDen d.offers < stageBadQ i ∧
      stageFailQ i < stageBadQ i := by
  decide +kernel

/-- Real-valued geometric offer multiplier bound for every stage `i : Fin 4`:
`blockRate BUDGET_SIGN * x_i / (1 - blockRate BUDGET_SIGN * (1 - x_i)) ≤ multiplier_i / 10^10`. -/
theorem geometric_retry_le_multiplier (i : Fin 4) :
    let x : ℝ := (stageHitQ i : ℝ)
    let r : ℝ := blockRate BUDGET_SIGN
    0 < 1 - r * (1 - x) ∧
      r * x / (1 - r * (1 - x)) ≤ ((CountScreen.data i.val).multiplier : ℝ) / 10 ^ 10 := by
  dsimp only
  have hst := stage_surcharge_ok i
  rcases hst with ⟨hscr_pos, _, _, _, hnum_lt, hrate_lt, hmult, _, _⟩
  have hx_pos : (0 : ℚ) < stageHitQ i := by
    unfold stageHitQ stageHitNum stageHitDen k131
    exact div_pos (Nat.cast_pos.mpr (Nat.mul_pos (by decide) hscr_pos)) (by positivity)
  have hx_lt1 : stageHitQ i < 1 := by
    unfold stageHitQ
    rw [div_lt_one (by unfold stageHitDen; positivity)]
    exact_mod_cast hnum_lt
  have h1mx_nonneg : (0 : ℝ) ≤ 1 - (stageHitQ i : ℝ) := by
    have : (stageHitQ i : ℝ) ≤ 1 := by exact_mod_cast le_of_lt hx_lt1
    linarith
  have hr_le : blockRate BUDGET_SIGN ≤ (rate15 : ℝ) := le_of_lt blockRate_lt_rate15
  have hden_u : (0 : ℝ) < 1 - (rate15 : ℝ) * (1 - (stageHitQ i : ℝ)) := by
    have hq : (0 : ℚ) < 1 - rate15 * (1 - stageHitQ i) := sub_pos.mpr hrate_lt
    exact_mod_cast hq
  have hden_r : (0 : ℝ) < 1 - blockRate BUDGET_SIGN * (1 - (stageHitQ i : ℝ)) := by
    have hmul : blockRate BUDGET_SIGN * (1 - (stageHitQ i : ℝ)) ≤
        (rate15 : ℝ) * (1 - (stageHitQ i : ℝ)) :=
      mul_le_mul_of_nonneg_right hr_le h1mx_nonneg
    linarith
  refine ⟨hden_r, ?_⟩
  rw [div_le_iff₀ hden_r]
  have hmult_r : (rate15 : ℝ) * (stageHitQ i : ℝ) ≤
      (((CountScreen.data i.val).multiplier : ℝ) / 10 ^ 10) *
        (1 - (rate15 : ℝ) * (1 - (stageHitQ i : ℝ))) := by
    simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_sub, Rat.cast_pow,
      Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr hmult
  have hrx : blockRate BUDGET_SIGN * (stageHitQ i : ℝ) ≤ (rate15 : ℝ) * (stageHitQ i : ℝ) :=
    mul_le_mul_of_nonneg_right hr_le (by exact_mod_cast le_of_lt hx_pos)
  have hden_ge : 1 - (rate15 : ℝ) * (1 - (stageHitQ i : ℝ)) ≤
      1 - blockRate BUDGET_SIGN * (1 - (stageHitQ i : ℝ)) := by
    have hmul : blockRate BUDGET_SIGN * (1 - (stageHitQ i : ℝ)) ≤
        (rate15 : ℝ) * (1 - (stageHitQ i : ℝ)) :=
      mul_le_mul_of_nonneg_right hr_le h1mx_nonneg
    linarith
  calc
    blockRate BUDGET_SIGN * (stageHitQ i : ℝ)
      ≤ (rate15 : ℝ) * (stageHitQ i : ℝ) := hrx
    _ ≤ (((CountScreen.data i.val).multiplier : ℝ) / 10 ^ 10) *
          (1 - (rate15 : ℝ) * (1 - (stageHitQ i : ℝ))) := hmult_r
    _ ≤ (((CountScreen.data i.val).multiplier : ℝ) / 10 ^ 10) *
          (1 - blockRate BUDGET_SIGN * (1 - (stageHitQ i : ℝ))) :=
        mul_le_mul_of_nonneg_left hden_ge (by positivity)

/-! ### 3. Real-valued `SignLogCapMomentFlow2752.Sheet` & scan supermartingale (`7.8.4`, `7.8.4.2..5`) -/

abbrev Level := Fin 15

/-- Exact real-valued unnormalized price sheet matching `Alias29.U2752.LogCap.Price.Sheet`
(`src/SignLogCapMomentFlow2752.lean`). -/
structure Sheet where
  value : Level → ℝ
  skip : Level → ℝ
  shared : Level → ℝ
  owner : Level → ℝ
  gain : Fin 3 → ℝ
  loss : Fin 3 → Level → ℝ
  nonneg : ∀ k, 0 ≤ gain k
  start : value 0 ≤ 20324
  step : ∀ j, skip j + shared j +
    (gain 2 * (gain 1 * (gain 0 * owner j + loss 0 j) + loss 1 j) + loss 2 j) ≤ value j

inductive Kind
  | skip | shared | fresh
  deriving DecidableEq

structure Trace (X : Type) where
  fee : ℕ → X → ℕ
  live : ℕ → X → Option Level
  kind : ℕ → X → Kind
  inner : ℕ → Level → Fin 3 → ℝ

section Flow
variable {X : Type} [Fintype X] (p : Sheet) (t : Trace X)

def spent (i : ℕ) (x : X) : ℝ := blockRate BUDGET_SIGN ^ t.fee i x

def quote (i : ℕ) (x : X) : ℝ :=
  spent t i x * (t.live i x).elim 1 p.value

def weight (i : ℕ) (j : Level) : ℝ :=
  𝔼 x, if t.live i x = some j then spent t i x else 0

def part (i : ℕ) (j : Level) (k : Kind) : ℝ :=
  𝔼 x, if t.live i x = some j ∧ t.kind i x = k then quote p t (i + 1) x else 0

def OwnerCost : Prop :=
  ∀ i, i < 2 ^ 25 → ∀ j, t.inner i j 0 ≤ weight t i j * p.owner j

def Replay : Prop :=
  ∀ i, i < 2 ^ 25 → ∀ j, part p t i j .shared ≤ weight t i j * p.shared j

structure StageLaws : Prop where
  frozen : ∀ i, i < 2 ^ 25 → ∀ x, t.live i x = none → quote p t (i + 1) x ≤ quote p t i x
  skip : ∀ i, i < 2 ^ 25 → ∀ j, part p t i j .skip ≤ weight t i j * p.skip j
  ht0 : ∀ i, i < 2 ^ 25 → ∀ j,
    t.inner i j 1 ≤ p.gain 0 * t.inner i j 0 + weight t i j * p.loss 0 j
  ht1 : ∀ i, i < 2 ^ 25 → ∀ j,
    t.inner i j 2 ≤ p.gain 1 * t.inner i j 1 + weight t i j * p.loss 1 j
  ht2 : ∀ i, i < 2 ^ 25 → ∀ j,
    part p t i j .fresh ≤ p.gain 2 * t.inner i j 2 + weight t i j * p.loss 2 j

theorem live_bound (laws : StageLaws p t) (replay : Replay p t) (owner : OwnerCost p t)
    {i : ℕ} (hi : i < 2 ^ 25) (j : Level) :
    part p t i j .skip + part p t i j .shared + part p t i j .fresh ≤
      weight t i j * p.value j := by
  have hw : 0 ≤ weight t i j := by
    apply Finset.expect_nonneg
    intro x _
    split
    · exact pow_nonneg (zero_le_one.trans (blockRate_one _)) _
    · exact le_rfl
  have h0 := mul_le_mul_of_nonneg_left (owner i hi j) (p.nonneg 0)
  have h1 := mul_le_mul_of_nonneg_left ((laws.ht0 i hi j).trans
    (add_le_add_left h0 _)) (p.nonneg 1)
  have h2 := mul_le_mul_of_nonneg_left ((laws.ht1 i hi j).trans
    (add_le_add_left h1 _)) (p.nonneg 2)
  refine (add_le_add (add_le_add (laws.skip i hi j) (replay i hi j))
    ((laws.ht2 i hi j).trans (add_le_add_left h2 _))).trans ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (p.step j) hw)

def restricted (i : ℕ) (j : Option Level) (f : X → ℝ) : ℝ :=
  𝔼 x, if t.live i x = j then f x else 0

theorem split_live (i : ℕ) (f : X → ℝ) :
    (𝔼 x, f x) = restricted t i none f + ∑ j : Level, restricted t i (some j) f := by
  unfold restricted
  rw [← Finset.expect_sum_comm, ← Finset.expect_add_distrib]
  apply Finset.expect_congr rfl
  intro x _
  cases t.live i x <;> simp

theorem restricted_after (i : ℕ) (j : Level) :
    restricted t i (some j) (quote p t (i + 1)) =
      part p t i j .skip + part p t i j .shared + part p t i j .fresh := by
  unfold restricted part
  rw [← Finset.expect_add_distrib, ← Finset.expect_add_distrib]
  apply Finset.expect_congr rfl
  intro x _
  cases t.kind i x <;> simp

theorem restricted_before (i : ℕ) (j : Level) :
    restricted t i (some j) (quote p t i) = weight t i j * p.value j := by
  unfold restricted weight
  rw [Finset.expect_mul]
  apply Finset.expect_congr rfl
  intro x _
  by_cases e : t.live i x = some j <;> simp [e, quote]

theorem one_scan (laws : StageLaws p t) (replay : Replay p t) (owner : OwnerCost p t)
    {i : ℕ} (hi : i < 2 ^ 25) :
    (𝔼 x, quote p t (i + 1) x) ≤ 𝔼 x, quote p t i x := by
  rw [split_live t i (quote p t (i + 1)), split_live t i (quote p t i)]
  apply add_le_add
  · unfold restricted
    apply Finset.expect_le_expect
    intro x _
    split
    · exact laws.frozen i hi x ‹_›
    · exact le_rfl
  · apply Finset.sum_le_sum
    intro j _
    rw [restricted_after, restricted_before]
    exact live_bound p t laws replay owner hi j

theorem scans (laws : StageLaws p t) (replay : Replay p t) (owner : OwnerCost p t)
    (i : ℕ) (hi : i ≤ 2 ^ 25) :
    (𝔼 x, quote p t i x) ≤ 𝔼 x, quote p t 0 x := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    exact (one_scan p t laws replay owner (i := i) hi).trans (ih (by omega))

end Flow

/-! ### 4. Parameterized rational sheet builder & 15-level certificates (`7.8.4.5`, `7.8.4.6`) -/

def valAt (quotes : Fin 15 → ℕ) (j : Level) : ℚ := (quotes j : ℚ) / 10 ^ 6

def nextValAt (quotes : Fin 15 → ℕ) (j : Level) : ℚ :=
  if h : j.val + 1 < 15 then (quotes ⟨j.val + 1, h⟩ : ℚ) / 10 ^ 6 else 1

def skipCoeffQ (j : ℕ) : ℚ :=
  rate15 * (1 - accept2752 + accept2752 * ((j : ℚ) / 360))

def skipAt (quotes : Fin 15 → ℕ) (j : Level) : ℚ :=
  skipCoeffQ j.val * valAt quotes j

def y0At (terminalBlocks : ℕ) (v : ℚ) : ℚ :=
  stageA 0 * priceQ terminalBlocks + stageF 0 * v

def y1At (terminalBlocks : ℕ) (v : ℚ) : ℚ :=
  stageA 1 * y0At terminalBlocks v + stageF 1 * v

def y2At (terminalBlocks : ℕ) (v : ℚ) : ℚ :=
  stageA 2 * y1At terminalBlocks v + stageF 2 * v

def y3At (terminalBlocks : ℕ) (v : ℚ) : ℚ :=
  stageA 3 * y2At terminalBlocks v + stageF 3 * v

def repeatsAt (terminalBlocks : ℕ) (v : ℚ) : ℚ :=
  sharedMass 0 * y0At terminalBlocks v * hardPrice 1 * hardPrice 2 * hardPrice 3 +
    sharedMass 1 * y1At terminalBlocks v * hardPrice 2 * hardPrice 3 +
    sharedMass 2 * y2At terminalBlocks v * hardPrice 3

def paidScale (extraBlocks : ℕ) : ℚ :=
  rate15 * accept2752 * priceQ extraBlocks

def sharedAt (terminalBlocks extraBlocks : ℕ) (quotes : Fin 15 → ℕ) (j : Level) : ℚ :=
  paidScale extraBlocks * ((6 * j.val : ℚ) / 5) * repeatsAt terminalBlocks (nextValAt quotes j)

def ownerAt (terminalBlocks extraBlocks : ℕ) (quotes : Fin 15 → ℕ) (j : Level) : ℚ :=
  paidScale extraBlocks * y0At terminalBlocks (nextValAt quotes j)

def gainQ : Fin 3 → ℚ
  | ⟨0, _⟩ => stageA 1
  | ⟨1, _⟩ => stageA 2
  | ⟨2, _⟩ => stageA 3

def lossAt (extraBlocks : ℕ) (quotes : Fin 15 → ℕ) (r : Fin 3) (j : Level) : ℚ :=
  match r with
  | ⟨0, _⟩ => paidScale extraBlocks * stageF 1 * nextValAt quotes j
  | ⟨1, _⟩ => paidScale extraBlocks * stageF 2 * nextValAt quotes j
  | ⟨2, _⟩ => paidScale extraBlocks * stageF 3 * nextValAt quotes j

theorem gainQ_nonneg (k : Fin 3) : 0 ≤ gainQ k := by
  have h : ∀ r : Fin 3, 0 ≤ gainQ r := by decide +kernel
  exact h k

/-- Factored `Bool` verifier evaluating `stageA`, `stageF`, `hardPrice`, and `priceQ` once
across all 15 levels (`decide +kernel`). -/
def checkLevels (terminalBlocks extraBlocks : ℕ) (quotes : Fin 15 → ℕ) : Bool :=
  let pTerm := priceQ terminalBlocks
  let pScale := paidScale extraBlocks
  let a0 := stageA 0
  let a1 := stageA 1
  let a2 := stageA 2
  let a3 := stageA 3
  let f0 := stageF 0
  let f1 := stageF 1
  let f2 := stageF 2
  let f3 := stageF 3
  let h1 := hardPrice 1
  let h2 := hardPrice 2
  let h3 := hardPrice 3
  (List.finRange 15).all fun j =>
    let vj := valAt quotes j
    let vnext := nextValAt quotes j
    let y0 := a0 * pTerm + f0 * vnext
    let o0 := pScale * y0
    let l0 := pScale * f1 * vnext
    let l1 := pScale * f2 * vnext
    let l2 := pScale * f3 * vnext
    let y1 := a1 * y0 + f1 * vnext
    let y2 := a2 * y1 + f2 * vnext
    let rep := sharedMass 0 * y0 * h1 * h2 * h3 + sharedMass 1 * y1 * h2 * h3 + sharedMass 2 * y2 * h3
    let sk := skipCoeffQ j.val * vj
    let sh := pScale * ((6 * j.val : ℚ) / 5) * rep
    decide (sk + sh + (a3 * (a2 * (a1 * o0 + l0) + l1) + l2) ≤ vj)

theorem checkLevels_sound {terminalBlocks extraBlocks : ℕ} {quotes : Fin 15 → ℕ}
    (h : checkLevels terminalBlocks extraBlocks quotes = true) (j : Level) :
    skipAt quotes j + sharedAt terminalBlocks extraBlocks quotes j +
      (gainQ 2 * (gainQ 1 * (gainQ 0 * ownerAt terminalBlocks extraBlocks quotes j +
        lossAt extraBlocks quotes 0 j) + lossAt extraBlocks quotes 1 j) +
        lossAt extraBlocks quotes 2 j) ≤ valAt quotes j := by
  have hall := List.all_eq_true.mp h j (List.mem_finRange j)
  exact of_decide_eq_true hall

/-- Factored `Bool` tightness check: reducing any `V_j` by `10⁻⁶` breaks level `j`'s inequality. -/
def checkTightMillionth (terminalBlocks extraBlocks : ℕ) (quotes : Fin 15 → ℕ) : Bool :=
  let pTerm := priceQ terminalBlocks
  let pScale := paidScale extraBlocks
  let a0 := stageA 0
  let a1 := stageA 1
  let a2 := stageA 2
  let a3 := stageA 3
  let f0 := stageF 0
  let f1 := stageF 1
  let f2 := stageF 2
  let f3 := stageF 3
  let h1 := hardPrice 1
  let h2 := hardPrice 2
  let h3 := hardPrice 3
  (List.finRange 15).all fun j =>
    let vjMinus := valAt quotes j - (1 : ℚ) / 10 ^ 6
    let vnext := nextValAt quotes j
    let y0 := a0 * pTerm + f0 * vnext
    let o0 := pScale * y0
    let l0 := pScale * f1 * vnext
    let l1 := pScale * f2 * vnext
    let l2 := pScale * f3 * vnext
    let y1 := a1 * y0 + f1 * vnext
    let y2 := a2 * y1 + f2 * vnext
    let rep := sharedMass 0 * y0 * h1 * h2 * h3 + sharedMass 1 * y1 * h2 * h3 + sharedMass 2 * y2 * h3
    let skMinus := skipCoeffQ j.val * vjMinus
    let sh := pScale * ((6 * j.val : ℚ) / 5) * rep
    decide (vjMinus < skMinus + sh + (a3 * (a2 * (a1 * o0 + l0) + l1) + l2))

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

theorem quotes15_levels_ok : checkLevels 154 0 quotes15 = true := by
  decide +kernel

/-- Every one of the 15 quotes is `10⁻⁶`-tight: lowering `V_j` by `1 / 10^6` violates step `j`. -/
theorem quotes15_tight_millionth_check : checkTightMillionth 154 0 quotes15 = true := by
  decide +kernel

theorem sheet15_tight_millionth (j : Level) :
    let vjMinus := valAt quotes15 j - (1 : ℚ) / 10 ^ 6
    vjMinus <
      skipCoeffQ j.val * vjMinus + sharedAt 154 0 quotes15 j +
        (gainQ 2 * (gainQ 1 * (gainQ 0 * ownerAt 154 0 quotes15 j +
          lossAt 0 quotes15 0 j) + lossAt 0 quotes15 1 j) + lossAt 0 quotes15 2 j) := by
  have hall := List.all_eq_true.mp quotes15_tight_millionth_check j (List.mem_finRange j)
  exact of_decide_eq_true hall

/-- Lift any validated rational 15-level quote table with `quotes 0 ≤ 20324000000` directly into
the real-valued `Sheet` interface (`SignLogCapMomentFlow2752.Sheet`). -/
def mkRealSheet (terminalBlocks extraBlocks : ℕ) (quotes : Fin 15 → ℕ)
    (hlev : checkLevels terminalBlocks extraBlocks quotes = true)
    (hstart : quotes 0 ≤ 20324 * 10 ^ 6) : Sheet where
  value j := (valAt quotes j : ℝ)
  skip j := (skipAt quotes j : ℝ)
  shared j := (sharedAt terminalBlocks extraBlocks quotes j : ℝ)
  owner j := (ownerAt terminalBlocks extraBlocks quotes j : ℝ)
  gain k := (gainQ k : ℝ)
  loss r j := (lossAt extraBlocks quotes r j : ℝ)
  nonneg k := by exact_mod_cast gainQ_nonneg k
  start := by
    have hq : valAt quotes 0 ≤ 20324 := by
      unfold valAt
      rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 10 ^ 6)]
      exact_mod_cast hstart
    exact_mod_cast hq
  step j := by
    have hq := checkLevels_sound hlev j
    exact_mod_cast hq

/-- **Primary 15-level real-valued signing `Sheet` (`StepCensus 7.8.4` & `7.8.4.5`):**
`V₀ = 20323.937922 ≤ 20324`, `154`-block terminal output, all-stage success surcharge. -/
def sheet15 : Sheet :=
  mkRealSheet 154 0 quotes15 quotes15_levels_ok (by decide)

theorem sheet15_moment_rat :
    priceQ 395261 * valAt quotes15 0 ≤ (65517501596 : ℚ) / 10 ^ 6 := by
  decide +kernel

/-- Real-valued terminal signing moment (`StepCensus 7.8.4.5`):
`blockRate BUDGET_SIGN ^ 395261 * sheet15.value 0 ≤ 65517.501596 < 2^16 = 65536`. -/
theorem sheet15_terminal_moment_real :
    blockRate BUDGET_SIGN ^ 395261 * sheet15.value 0 ≤ (65517501596 : ℝ) / 10 ^ 6 ∧
      ((65517501596 : ℝ) / 10 ^ 6) < (2 : ℝ) ^ 16 := by
  constructor
  · have hpow : blockRate BUDGET_SIGN ^ 395261 ≤ (priceQ 395261 : ℝ) :=
      blockRate_pow_le_priceQ (by norm_num)
    have hv0 : (0 : ℝ) ≤ sheet15.value 0 := by
      change (0 : ℝ) ≤ (valAt quotes15 0 : ℝ)
      unfold valAt quotes15
      positivity
    have h1 : blockRate BUDGET_SIGN ^ 395261 * sheet15.value 0 ≤
        (priceQ 395261 : ℝ) * (valAt quotes15 0 : ℝ) :=
      mul_le_mul_of_nonneg_right hpow hv0
    have h2 : (priceQ 395261 : ℝ) * (valAt quotes15 0 : ℝ) ≤ (65517501596 : ℝ) / 10 ^ 6 := by
      simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using
        (Rat.cast_le (K := ℝ)).mpr sheet15_moment_rat
    exact h1.trans h2
  · norm_num

/-! ### 5. Uniform additive per-payment block margin (`StepCensus 7.8.4.6`) -/

/-- Zero-tail quotes with `+154` uniform extra blocks on every paid attempt (including failures):
still satisfies `V₀ = 20323.951537 ≤ 20324` (`Sheet.start`) and moment `≤ 65517.545486 < 65536`. -/
def quotesExtra154 : Fin 15 → ℕ
  | ⟨0, _⟩ => 20323951537
  | ⟨1, _⟩ => 25301974833
  | ⟨2, _⟩ => 30318829427
  | ⟨3, _⟩ => 35374971594
  | ⟨4, _⟩ => 40470864783
  | ⟨5, _⟩ => 45606979768
  | ⟨6, _⟩ => 50783794786
  | ⟨7, _⟩ => 56001795688
  | ⟨8, _⟩ => 61261476092
  | ⟨9, _⟩ => 66563337540
  | ⟨10, _⟩ => 71907889652
  | ⟨11, _⟩ => 77295650239
  | ⟨12, _⟩ => 82727132735
  | ⟨13, _⟩ => 88200182459
  | ⟨14, _⟩ => 93187057961

theorem quotesExtra154_levels_ok : checkLevels 0 154 quotesExtra154 = true := by
  decide +kernel

/-- Real-valued `Sheet` for zero tail + `154` uniform extra blocks per payment (`7.8.4.6`). -/
def sheet15_extra154 : Sheet :=
  mkRealSheet 0 154 quotesExtra154 quotesExtra154_levels_ok (by decide)

theorem sheet15_extra154_moment_real :
    blockRate BUDGET_SIGN ^ 395261 * sheet15_extra154.value 0 ≤ (65517545486 : ℝ) / 10 ^ 6 ∧
      ((65517545486 : ℝ) / 10 ^ 6) < (2 : ℝ) ^ 16 := by
  have hm : priceQ 395261 * valAt quotesExtra154 0 ≤ (65517545486 : ℚ) / 10 ^ 6 := by
    decide +kernel
  constructor
  · have hpow : blockRate BUDGET_SIGN ^ 395261 ≤ (priceQ 395261 : ℝ) :=
      blockRate_pow_le_priceQ (by norm_num)
    have hv0 : (0 : ℝ) ≤ sheet15_extra154.value 0 := by
      change (0 : ℝ) ≤ (valAt quotesExtra154 0 : ℝ)
      unfold valAt quotesExtra154
      positivity
    have h1 := mul_le_mul_of_nonneg_right hpow hv0
    have h2 : (priceQ 395261 : ℝ) * (valAt quotesExtra154 0 : ℝ) ≤ (65517545486 : ℝ) / 10 ^ 6 := by
      simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using
        (Rat.cast_le (K := ℝ)).mpr hm
    exact h1.trans h2
  · norm_num

/-- Zero-tail quotes with `+248` uniform extra blocks per payment:
closes the real terminal moment below `2^16 = 65536` (`65535.812933 < 65536`, `7.8.4.6`). -/
def quotesExtra248 : Fin 15 → ℕ
  | ⟨0, _⟩ => 20329618213
  | ⟨1, _⟩ => 25309031518
  | ⟨2, _⟩ => 30327287780
  | ⟨3, _⟩ => 35384843420
  | ⟨4, _⟩ => 40482162038
  | ⟨5, _⟩ => 45619714557
  | ⟨6, _⟩ => 50797979369
  | ⟨7, _⟩ => 56017442483
  | ⟨8, _⟩ => 61278597677
  | ⟨9, _⟩ => 66581946652
  | ⟨10, _⟩ => 71927999196
  | ⟨11, _⟩ => 77317273286
  | ⟨12, _⟩ => 82750282513
  | ⟨13, _⟩ => 88224870130
  | ⟨14, _⟩ => 93213002025

theorem quotesExtra248_levels_ok : checkLevels 0 248 quotesExtra248 = true := by
  decide +kernel

theorem quotesExtra248_moment_real :
    blockRate BUDGET_SIGN ^ 395261 * (valAt quotesExtra248 0 : ℝ) ≤ (65535812933 : ℝ) / 10 ^ 6 ∧
      ((65535812933 : ℝ) / 10 ^ 6) < (2 : ℝ) ^ 16 := by
  have hm : priceQ 395261 * valAt quotesExtra248 0 ≤ (65535812933 : ℚ) / 10 ^ 6 := by
    decide +kernel
  constructor
  · have hpow : blockRate BUDGET_SIGN ^ 395261 ≤ (priceQ 395261 : ℝ) :=
      blockRate_pow_le_priceQ (by norm_num)
    have hv0 : (0 : ℝ) ≤ (valAt quotesExtra248 0 : ℝ) := by
      unfold valAt quotesExtra248
      positivity
    have h1 := mul_le_mul_of_nonneg_right hpow hv0
    have h2 : (priceQ 395261 : ℝ) * (valAt quotesExtra248 0 : ℝ) ≤ (65535812933 : ℝ) / 10 ^ 6 := by
      simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using
        (Rat.cast_le (K := ℝ)).mpr hm
    exact h1.trans h2
  · norm_num

#print axioms pow_le_powerQ
#print axioms blockRate_lt_rate15
#print axioms blockRate_pow_le_priceQ
#print axioms blockRate_width_le_six_fifths
#print axioms wholeCacheSlack_ok
#print axioms stage_surcharge_ok
#print axioms geometric_retry_le_multiplier
#print axioms live_bound
#print axioms scans
#print axioms sheet15
#print axioms sheet15_tight_millionth
#print axioms sheet15_terminal_moment_real
#print axioms sheet15_extra154
#print axioms sheet15_extra154_moment_real
#print axioms quotesExtra248_levels_ok
#print axioms quotesExtra248_moment_real

end
end Uniform2752.SignSheet15
