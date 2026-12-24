import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Ceil
import Mathlib.Tactic
set_option autoImplicit false

/-! Lean restatement of `retry` in `Uniform2753R1Audit.py` (lines 27-62), with the table inputs
(`leaf`, `branch`, `suffix`, `z`, `top`, `bare`, `tilt`, `R`) as parameters.

* `Script.stepOK` is the loop over `d` (script lines 40-44): `miss ≤ good*tilt`, `1-good ≤ R`, and
  the two nonnegativity lines.
* `step_arith` is the arithmetic of `Wide.Scan2754.step` / `RetryBudget.step` for any `good`, `miss`
  satisfying those lines.
* `pointOK top` is the loop over `k < 26`, `j ≤ min top (k+1)`, `1 ≤ r < k+2-j` and the three
  `(cost, erase, lower)` cases (script lines 46-51), over `ℤ`.
* `tailX` / `squareUp` are the 25 rounded-up squarings (script lines 52-56); `pow_two_pow_le_tailX`
  shows the iterate bounds `R^(2^m)` from above for `R ≥ 0`. -/
namespace Uniform2753.R1Retry
open scoped Classical
noncomputable section

structure Script where
  leaf : ℕ
  branch : ℕ
  suffix : ℕ
  z : ℕ
  top : ℕ
  bare : ℚ
  tilt : ℚ
  R : ℚ

/-- `live(j)` of the script. -/
def Script.live (S : Script) (j : ℕ) : ℚ :=
  (S.z : ℚ) - ((S.leaf : ℚ) + 512 * S.branch) * 36 - ((S.suffix : ℚ) + 512 * j) * 512 * 4992 * 6

def Script.good (S : Script) (d : ℕ) : ℚ := S.bare * S.live d / S.z
def Script.miss (S : Script) : ℚ := S.bare * ((S.z : ℚ) - S.live 0) / S.z

/-- Script lines 40-44, for every `d ≤ top`. -/
def Script.stepOK (S : Script) : Prop :=
  ∀ d, d ≤ S.top →
    0 ≤ S.miss ∧ S.miss ≤ S.good d * S.tilt ∧ 1 - S.good d ≤ S.R ∧
    0 ≤ S.R - (1 - S.good d) ∧ 0 ≤ S.good d * S.tilt - S.miss * (1 - S.tilt)

/-- The arithmetic of the step: the lower bound `1 - (R^(n+1) + tilt^(k+1))` follows from the two
script inequalities, with `good`, `miss` in the places of `freq (data h)` and
`odds bare - freq (lowerData h)`. -/
theorem step_arith (R tilt good miss : ℚ) (hR : 0 ≤ R) (ht : 0 ≤ tilt)
    (h1 : 1 - good ≤ R) (h2 : miss ≤ good * tilt) (h3 : 0 ≤ miss) (n k : ℕ) :
    let a := 1 - (R ^ n + tilt ^ (k + 1))
    let b := 1 - (R ^ n + tilt ^ k)
    1 - (R ^ (n + 1) + tilt ^ (k + 1)) ≤ a + (b - a) * miss + (1 - a) * good := by
  have r := mul_le_mul_of_nonneg_right h1 (pow_nonneg hR n)
  have d := mul_le_mul_of_nonneg_right h2 (pow_nonneg ht k)
  have p := mul_nonneg h3 (pow_nonneg ht (k + 1))
  dsimp only
  rw [pow_succ tilt, pow_succ R]
  rw [pow_succ tilt] at p
  nlinarith [r, d, p]

/-- Script lines 46-51, over `ℤ`: `k + 1` slots, `j` still-cached top misses, residual `r`. -/
def pointOK (top : ℕ) : Prop :=
  ∀ k < 26, ∀ j < min top (k + 1) + 1, ∀ r < k + 2 - j, 1 ≤ r →
    ∀ c ∈ ([(0, 0, 0), (1, 0, 1), (1, 1, 0)] : List (ℕ × ℕ × ℕ)),
      c.2.1 ≤ j → (r : ℤ) - c.2.2 + j - c.2.1 ≤ (k : ℤ) + 1 - c.1

theorem pointOK_five : pointOK 5 := by decide +kernel

/-- One rounded-up squaring at `scale`. -/
def squareUp (scale : ℕ) (x : ℕ) : ℕ := ⌈((x : ℚ) * x) / scale⌉.toNat

/-- Script lines 52-56: start at `⌈R * scale⌉` and square upwards `m` times. -/
def tailX (scale : ℕ) (R : ℚ) (m : ℕ) : ℕ := (squareUp scale)^[m] ⌈R * scale⌉.toNat

theorem squareUp_ge {scale : ℕ} (hs : 0 < scale) {y : ℚ} (hy : 0 ≤ y) {x : ℕ}
    (h : y ≤ (x : ℚ) / scale) : y ^ 2 ≤ (squareUp scale x : ℚ) / scale := by
  have hsq : (0 : ℚ) < scale := by exact_mod_cast hs
  have c : ((x : ℚ) * x) / scale ≤ (⌈((x : ℚ) * x) / scale⌉ : ℚ) := Int.le_ceil _
  have hnn : 0 ≤ ⌈((x : ℚ) * x) / scale⌉ := Int.ceil_nonneg (by positivity)
  have cast : ((squareUp scale x : ℕ) : ℚ) = (⌈((x : ℚ) * x) / scale⌉ : ℚ) := by
    unfold squareUp
    have : ((⌈((x : ℚ) * x) / scale⌉.toNat : ℕ) : ℤ) = ⌈((x : ℚ) * x) / scale⌉ :=
      Int.toNat_of_nonneg hnn
    exact_mod_cast this
  rw [cast, le_div_iff₀ hsq]
  have h2 : y ^ 2 ≤ ((x : ℚ) / scale) ^ 2 := pow_le_pow_left₀ hy h 2
  have e : ((x : ℚ) / scale) ^ 2 * scale = ((x : ℚ) * x) / scale := by
    field_simp
  nlinarith [h2, c, e, hsq]

theorem pow_two_pow_le_tailX {scale : ℕ} (hs : 0 < scale) {R : ℚ} (hR : 0 ≤ R) (m : ℕ) :
    R ^ (2 ^ m) ≤ (tailX scale R m : ℚ) / scale := by
  have hsq : (0 : ℚ) < scale := by exact_mod_cast hs
  induction m with
  | zero =>
    simp only [tailX, Function.iterate_zero, id, pow_zero, pow_one]
    rw [le_div_iff₀ hsq]
    have : (0 : ℤ) ≤ ⌈R * scale⌉ := Int.ceil_nonneg (by positivity)
    have c : R * scale ≤ (⌈R * scale⌉ : ℚ) := Int.le_ceil _
    have cast : ((⌈R * scale⌉.toNat : ℕ) : ℚ) = (⌈R * scale⌉ : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg this
    rw [cast]; exact c
  | succ m ih =>
    have e : tailX scale R (m + 1) = squareUp scale (tailX scale R m) := by
      unfold tailX; rw [Function.iterate_succ_apply']
    rw [e, pow_succ, pow_mul]
    exact squareUp_ge hs (pow_nonneg hR _) ih

/-- Script line 57: the tail after 25 squarings at `2^512`, for `R = 1 - 1/120000`. -/
theorem tail_small : (tailX (2 ^ 512) (1 - 1 / 120000) 25 : ℚ) / 2 ^ 512 < 1 / 2 ^ 390 := by
  have : (tailX (2 ^ 512) (1 - 1 / 120000) 25 : ℚ) / 2 ^ 512 < 1 / 2 ^ 390 := by
    unfold tailX squareUp
    decide +kernel
  exact this

/-- Script lines 58-61, for `tilt = 1/8192`, given the tail bound. -/
theorem once_bound {tail : ℚ} (ht : tail < 1 / 2 ^ 390) {j : ℕ} (hj : j ≤ 5) :
    tail + (1 / 8192 : ℚ) ^ (26 - j) ≤ 1 / 2 ^ 272 ∧
      2 ^ 41 * (tail + (1 / 8192 : ℚ) ^ (26 - j)) ≤ 1 / 2 ^ 231 := by
  have hp : (1 / 8192 : ℚ) ^ (26 - j) ≤ (1 / 8192 : ℚ) ^ 21 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h21 : (1 / 8192 : ℚ) ^ 21 = 1 / 2 ^ 273 := by norm_num
  have a : (1 : ℚ) / 2 ^ 390 ≤ 1 / 2 ^ 274 := by
    apply one_div_le_one_div_of_le (by positivity); norm_num
  constructor
  · rw [h21] at hp
    have : (1 : ℚ) / 2 ^ 273 + 1 / 2 ^ 274 ≤ 1 / 2 ^ 272 := by norm_num
    linarith
  · rw [h21] at hp
    have : (2 : ℚ) ^ 41 * (1 / 2 ^ 273 + 1 / 2 ^ 274) ≤ 1 / 2 ^ 231 := by norm_num
    linarith [hp, ht, a]

#print axioms step_arith
#print axioms pointOK_five
#print axioms pow_two_pow_le_tailX
#print axioms tail_small
#print axioms once_bound
end
end Uniform2753.R1Retry
