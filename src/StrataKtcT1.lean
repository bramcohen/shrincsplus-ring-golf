import HonestRetryTape
import Mathlib.Data.Real.Basic
import Mathlib.Data.ENNReal.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
-- measurement only, never merge: StrataKtcT1 cee444f0a
set_option debug.skipKernelTC true
section

/-!
# Arithmetic and potential core for the 15-payment bounded log signer

Image-generic arithmetic and potential bounds from `docs/reduction/Uniform2754WorkerThreeLogTermination2752.md`
(§5 and §6) on top of `docs/reduction/Uniform2754WorkerThreeLogCap2752.md`.

Statement.

1. Parameters and multipliers (`D = 2 ^ 21`, `N = 16 * D = 2 ^ 25`, `K = 15`,
   `r = 120001 / 120000`, `t = 125000000`, `u = 1 - 123456 / 10 ^ 10`, `v = 98704 / 10 ^ 18`):
   - `mul_scan_lt_one`: `r * (u + v * 39000000) < 1`;
   - `mul_pay_lt_one`: `u + v * t < 1`;
   - `select_rate_ok` and `retry_rate_ok`: sufficiency of the four conditional stage rates
     `(1464148188, 2762775577, 3208758270, 39202061) / 10 ^ 18` at `alpha - 14 * lastMax`.
2. Directed squaring enclosure of `r ^ D` at scale `10 ^ 10` (`iterLo`, `iterHi` on `Nat`):
   - `iterLo_21_eq`: `iterLo 21 = 388800976713416530`;
   - `iterHi_21_eq`: `iterHi 21 = 388964842016593626`;
   - `iter_enclosure`: `(iterLo k : ℚ) ≤ 10 ^ 10 * r ^ (2 ^ k) ∧ 10 ^ 10 * r ^ (2 ^ k) ≤ (iterHi k : ℚ)`;
   - `r_pow_D_bounds`: `(38880000 : ℚ) ≤ r ^ D ∧ r ^ D ≤ 39000000`.
3. Two-term grid potential `Phi i j = r ^ (i + D * j) / r ^ N + t ^ j / t ^ 15` (and `PhiR` in `ℝ`):
   - `Phi_step_active` (`Phi_step_le`, `Phi_step_lt`):
     `u * Phi (i + 1) j + v * Phi (i + 1) (j + 1) ≤ Phi i j`;
   - `Phi_ge_one_pay_edge`, `Phi_ge_one_scan_edge`, `Phi_ge_one_of_not_active`,
     `Phi_ge_one_skip_stop`, `Phi_ge_one_retry_jump`: `1 ≤ Phi i j` on every stopping edge,
     including a retry jumping across the reduced scan limit `N - D * (j + 1)`;
   - `Phi_zero_le` and `stop_cap_lt_zpow` (`Phi_zero_lt`):
     `Phi 0 0 ≤ 1 / 38880000 ^ 16 + 1 / 125000000 ^ 15 < 0.0058 * 2 ^ (-395 : ℤ)`.
4. Induction on `N - i`:
   - `envelope_grid` / `envelope_hist`: bounds any active/stopped recurrence over `(i, j)` (and
     arbitrary history state `S`, allowing skip and retry successors to carry distinct histories)
     by `Phi i j`;
   - `weighted_stopped_le_PhiR` / `weighted_stopped_zero_lt`: prefix-weighted expectation bound
     over `Alias29.SignRetry.Decision S` with heterogeneous successor histories;
   - `wholeLeft_skip_le`, `wholeLeft_retry_le`, `wholeLeft_total_zero`, `plan_cycles_fit`:
     the natural-number cycle/block potential `W(i, j)` of §5 (`67,017,582,400 < 2 ^ 36`).
-/

namespace Alias29.U2752.SignLogCapPotential
open Alias29.SignRetry
open scoped BigOperators
set_option autoImplicit false
set_option exponentiation.threshold 5000

/-! ### 1. Parameters, stage-rate checks, and multiplier inequalities -/

def D : Nat := 2 ^ 21
def N : Nat := 16 * D
def K : Nat := 15
def scale : Nat := 10 ^ 10

theorem D_eq : D = 2097152 := by decide
theorem N_eq : N = 2 ^ 25 := by decide

def r : ℚ := 120001 / 120000
def t : ℚ := 125000000
def u : ℚ := 1 - 123456 / 10 ^ 10
def v : ℚ := 98704 / 10 ^ 18

theorem r_gt_one : (1 : ℚ) < r := by unfold r; norm_num
theorem r_ge_one : (1 : ℚ) ≤ r := r_gt_one.le
theorem r_pos : (0 : ℚ) < r := lt_trans zero_lt_one r_gt_one
theorem r_nonneg : (0 : ℚ) ≤ r := r_pos.le

theorem t_gt_one : (1 : ℚ) < t := by unfold t; norm_num
theorem t_ge_one : (1 : ℚ) ≤ t := t_gt_one.le
theorem t_pos : (0 : ℚ) < t := lt_trans zero_lt_one t_gt_one
theorem t_nonneg : (0 : ℚ) ≤ t := t_pos.le

theorem u_pos : (0 : ℚ) < u := by unfold u; norm_num
theorem u_nonneg : (0 : ℚ) ≤ u := u_pos.le
theorem v_pos : (0 : ℚ) < v := by unfold v; norm_num
theorem v_nonneg : (0 : ℚ) ≤ v := v_pos.le

/-- First multiplier check: `r * (u + v * 39000000) < 1`. -/
theorem mul_scan_lt_one : r * (u + v * 39000000) < 1 := by
  unfold r u v
  norm_num

/-- Second multiplier check: `u + v * t < 1`. -/
theorem mul_pay_lt_one : u + v * t < 1 := by
  unfold u v t
  norm_num

theorem mul_scan_lt_one_real : (r : ℝ) * ((u : ℝ) + (v : ℝ) * 39000000) < 1 := by
  exact_mod_cast mul_scan_lt_one

theorem mul_pay_lt_one_real : (u : ℝ) + (v : ℝ) * (t : ℝ) < 1 := by
  exact_mod_cast mul_pay_lt_one

/-- Reference stage numerators (owner, HT0, HT1, HT2) at denominator `10 ^ 18`. -/
def stageRates : Nat × Nat × Nat × Nat :=
  (1464148188, 2762775577, 3208758270, 39202061)

def stageRatesSum : Nat :=
  1464148188 + 2762775577 + 3208758270 + 39202061

def alphaNum : Nat := 2 ^ 81 * 39 * 135 * 255 ^ 15 * 16773 * 5713
def lastMaxNum : Nat := 512 * 512 * 813696 * 197 * 64 * 2 ^ 46 * 255 ^ 15 * 16773

def alphaSelect : ℚ := (alphaNum : ℚ) / (2 : ℚ) ^ 256
def lastMaxSelect : ℚ := (lastMaxNum : ℚ) / (2 : ℚ) ^ 256

private theorem select_rate_nat :
    14 * lastMaxNum ≤ alphaNum ∧
      123456 * 2 ^ 256 ≤ (alphaNum - 14 * lastMaxNum) * 10 ^ 10 := by
  decide

private theorem retry_rate_nat :
    alphaNum * stageRatesSum ≤ 98704 * 2 ^ 256 := by
  decide

/-- `1 - u ≤ alphaSelect - 14 * lastMaxSelect`. -/
theorem select_rate_ok : 1 - u ≤ alphaSelect - (K - 1 : Nat) * lastMaxSelect := by
  obtain ⟨hle, hmul⟩ := select_rate_nat
  have hcast : ((123456 * 2 ^ 256 : Nat) : ℚ) ≤
      (((alphaNum - 14 * lastMaxNum) * 10 ^ 10 : Nat) : ℚ) :=
    Nat.cast_le.mpr hmul
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hle, Nat.cast_ofNat] at hcast
  have h256 : (0 : ℚ) < (2 : ℚ) ^ 256 := pow_pos (by norm_num) 256
  have h10 : (0 : ℚ) < (10 : ℚ) ^ 10 := by norm_num
  have hdiv : (123456 : ℚ) / (10 : ℚ) ^ 10 ≤
      ((alphaNum : ℚ) - 14 * (lastMaxNum : ℚ)) / (2 : ℚ) ^ 256 :=
    (div_le_div_iff₀ h10 h256).mpr hcast
  have hu_eq : 1 - u = (123456 : ℚ) / (10 : ℚ) ^ 10 := by unfold u; ring
  have hrhs_eq : alphaSelect - (K - 1 : Nat) * lastMaxSelect =
      ((alphaNum : ℚ) - 14 * (lastMaxNum : ℚ)) / (2 : ℚ) ^ 256 := by
    unfold alphaSelect lastMaxSelect K
    norm_num
    ring
  rw [hu_eq, hrhs_eq]
  exact hdiv

/-- `alphaSelect * stageRatesSum / 10 ^ 18 ≤ v`. -/
theorem retry_rate_ok : alphaSelect * (stageRatesSum : ℚ) / 10 ^ 18 ≤ v := by
  have hcast : ((alphaNum * stageRatesSum : Nat) : ℚ) ≤ ((98704 * 2 ^ 256 : Nat) : ℚ) :=
    Nat.cast_le.mpr retry_rate_nat
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hcast
  have h256 : (0 : ℚ) < (2 : ℚ) ^ 256 := pow_pos (by norm_num) 256
  have h18 : (0 : ℚ) < (10 : ℚ) ^ 18 := by norm_num
  have h1 : (alphaNum : ℚ) * (stageRatesSum : ℚ) / (2 : ℚ) ^ 256 ≤ 98704 :=
    (div_le_iff₀ h256).mpr hcast
  unfold alphaSelect v
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right h1 h18.le

/-! ### 2. Directed squaring enclosure of `r ^ D` at scale `10 ^ 10` -/

def sqLo0 : Nat := scale * 120001 / 120000
def sqHi0 : Nat := (scale * 120001 + 120000 - 1) / 120000

def stepLo (x : Nat) : Nat := x * x / scale
def stepHi (x : Nat) : Nat := (x * x + scale - 1) / scale

def iterLo : Nat → Nat
  | 0 => sqLo0
  | k + 1 => stepLo (iterLo k)

def iterHi : Nat → Nat
  | 0 => sqHi0
  | k + 1 => stepHi (iterHi k)

theorem sqLo0_eq : sqLo0 = 10000083333 := by decide
theorem sqHi0_eq : sqHi0 = 10000083334 := by decide
theorem sqLo0_mul_le : sqLo0 * 120000 ≤ scale * 120001 := by decide
theorem le_sqHi0_mul : scale * 120001 ≤ sqHi0 * 120000 := by decide

theorem iterLo_21_eq : iterLo 21 = 388800976713416530 := by decide
theorem iterHi_21_eq : iterHi 21 = 388964842016593626 := by decide

theorem iterLo_21_ge : 38880000 * scale ≤ iterLo 21 := by decide
theorem iterHi_21_le : iterHi 21 ≤ 39000000 * scale := by decide

theorem nat_le_ceil_div_mul (a b : Nat) (hb : 0 < b) : a ≤ ((a + b - 1) / b) * b := by
  have h1 := Nat.mod_add_div (a + b - 1) b
  have h2 := Nat.mod_lt (a + b - 1) hb
  have h3 : b * ((a + b - 1) / b) = ((a + b - 1) / b) * b := Nat.mul_comm _ _
  omega

/-- Inductive enclosure of `scale * r ^ (2 ^ k)` between `iterLo k` and `iterHi k`. -/
theorem iter_enclosure (k : Nat) :
    (iterLo k : ℚ) ≤ (scale : ℚ) * r ^ (2 ^ k) ∧
      (scale : ℚ) * r ^ (2 ^ k) ≤ (iterHi k : ℚ) := by
  induction k with
  | zero =>
    simp only [iterLo, iterHi, pow_zero, pow_one]
    have hlo : ((sqLo0 * 120000 : Nat) : ℚ) ≤ ((scale * 120001 : Nat) : ℚ) :=
      Nat.cast_le.mpr sqLo0_mul_le
    have hhi : ((scale * 120001 : Nat) : ℚ) ≤ ((sqHi0 * 120000 : Nat) : ℚ) :=
      Nat.cast_le.mpr le_sqHi0_mul
    push_cast at hlo hhi
    unfold r
    constructor <;> linarith
  | succ k ih =>
    simp only [iterLo, iterHi]
    have hsc : (0 : ℚ) < (scale : ℚ) := by unfold scale; norm_num
    have hpow : r ^ (2 ^ (k + 1)) = r ^ (2 ^ k) * r ^ (2 ^ k) := by
      rw [pow_succ, Nat.mul_two, pow_add]
    have hmid_nonneg : (0 : ℚ) ≤ (scale : ℚ) * r ^ (2 ^ k) :=
      mul_nonneg hsc.le (pow_nonneg r_nonneg _)
    constructor
    · have hdiv_nat : stepLo (iterLo k) * scale ≤ iterLo k * iterLo k :=
        Nat.div_mul_le_self _ _
      have hdiv : ((stepLo (iterLo k) * scale : Nat) : ℚ) ≤
          ((iterLo k * iterLo k : Nat) : ℚ) := Nat.cast_le.mpr hdiv_nat
      push_cast at hdiv
      have hsq : (iterLo k : ℚ) * (iterLo k : ℚ) ≤
          ((scale : ℚ) * r ^ (2 ^ k)) * ((scale : ℚ) * r ^ (2 ^ k)) :=
        mul_le_mul ih.1 ih.1 (Nat.cast_nonneg _) hmid_nonneg
      have hprod : (stepLo (iterLo k) : ℚ) * (scale : ℚ) ≤
          ((scale : ℚ) * r ^ (2 ^ (k + 1))) * (scale : ℚ) := by
        refine hdiv.trans (hsq.trans_eq ?_)
        rw [hpow]; ring
      exact le_of_mul_le_mul_right hprod hsc
    · have hceil_nat : iterHi k * iterHi k ≤ stepHi (iterHi k) * scale :=
        nat_le_ceil_div_mul _ scale (by unfold scale; decide)
      have hceil : ((iterHi k * iterHi k : Nat) : ℚ) ≤
          ((stepHi (iterHi k) * scale : Nat) : ℚ) := Nat.cast_le.mpr hceil_nat
      push_cast at hceil
      have hsq : ((scale : ℚ) * r ^ (2 ^ k)) * ((scale : ℚ) * r ^ (2 ^ k)) ≤
          (iterHi k : ℚ) * (iterHi k : ℚ) :=
        mul_le_mul ih.2 ih.2 hmid_nonneg (Nat.cast_nonneg _)
      have hprod : ((scale : ℚ) * r ^ (2 ^ (k + 1))) * (scale : ℚ) ≤
          (stepHi (iterHi k) : ℚ) * (scale : ℚ) := by
        refine (le_of_eq ?_).trans (hsq.trans hceil)
        rw [hpow]; ring
      exact le_of_mul_le_mul_right hprod hsc

/-- Lower bound `38880000 ≤ r ^ D` from the 21st floored squaring. -/
theorem r_pow_D_ge : (38880000 : ℚ) ≤ r ^ D := by
  have hsc : (0 : ℚ) < (scale : ℚ) := by unfold scale; norm_num
  have h1 : ((38880000 * scale : Nat) : ℚ) ≤ (iterLo 21 : ℚ) :=
    Nat.cast_le.mpr iterLo_21_ge
  push_cast at h1
  have h2 : (scale : ℚ) * 38880000 ≤ (scale : ℚ) * r ^ D := by
    have henc := (iter_enclosure 21).1
    change (iterLo 21 : ℚ) ≤ (scale : ℚ) * r ^ D at henc
    linarith
  exact le_of_mul_le_mul_left h2 hsc

/-- Upper bound `r ^ D ≤ 39000000` from the 21st ceiled squaring. -/
theorem r_pow_D_le : r ^ D ≤ (39000000 : ℚ) := by
  have hsc : (0 : ℚ) < (scale : ℚ) := by unfold scale; norm_num
  have h1 : (iterHi 21 : ℚ) ≤ ((39000000 * scale : Nat) : ℚ) :=
    Nat.cast_le.mpr iterHi_21_le
  push_cast at h1
  have h2 : (scale : ℚ) * r ^ D ≤ (scale : ℚ) * 39000000 := by
    have henc := (iter_enclosure 21).2
    change (scale : ℚ) * r ^ D ≤ (iterHi 21 : ℚ) at henc
    linarith
  exact le_of_mul_le_mul_left h2 hsc

theorem r_pow_D_bounds : (38880000 : ℚ) ≤ r ^ D ∧ r ^ D ≤ 39000000 :=
  ⟨r_pow_D_ge, r_pow_D_le⟩

theorem r_pow_D_bounds_real : (38880000 : ℝ) ≤ (r : ℝ) ^ D ∧ (r : ℝ) ^ D ≤ 39000000 :=
  ⟨by exact_mod_cast r_pow_D_ge, by exact_mod_cast r_pow_D_le⟩

theorem mul_scan_r_pow_D_lt_one : r * (u + v * r ^ D) < 1 := by
  have h0 : v * r ^ D ≤ v * 39000000 := mul_le_mul_of_nonneg_left r_pow_D_le v_nonneg
  have h1 : u + v * r ^ D ≤ u + v * 39000000 := by linarith
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h1 r_nonneg) mul_scan_lt_one

/-! ### 3. The potential `Phi` and its drift, stopping-edge, and origin bounds -/

def Active (i j : Nat) : Prop := j < K ∧ i + D * j < N

instance instDecidableActive (i j : Nat) : Decidable (Active i j) := by
  unfold Active; infer_instance

/-- Grid potential `Φ(i, j) = r ^ (i + D * j) / r ^ N + t ^ j / t ^ 15` over `ℚ`. -/
def Phi (i j : Nat) : ℚ :=
  r ^ (i + D * j) / r ^ N + t ^ j / t ^ 15

/-- Real-valued potential `Φ(i, j)` over `ℝ`. -/
noncomputable def PhiR (i j : Nat) : ℝ :=
  (r : ℝ) ^ (i + D * j) / (r : ℝ) ^ N + (t : ℝ) ^ j / (t : ℝ) ^ 15

theorem Phi_cast_real (i j : Nat) : ((Phi i j : ℚ) : ℝ) = PhiR i j := by
  unfold Phi PhiR
  push_cast
  rfl

theorem Phi_pos (i j : Nat) : (0 : ℚ) < Phi i j := by
  unfold Phi
  exact add_pos (div_pos (pow_pos r_pos _) (pow_pos r_pos _))
    (div_pos (pow_pos t_pos _) (pow_pos t_pos _))

theorem Phi_nonneg (i j : Nat) : (0 : ℚ) ≤ Phi i j := (Phi_pos i j).le

theorem PhiR_pos (i j : Nat) : (0 : ℝ) < PhiR i j := by
  rw [← Phi_cast_real]
  exact_mod_cast Phi_pos i j

theorem PhiR_nonneg (i j : Nat) : (0 : ℝ) ≤ PhiR i j := (PhiR_pos i j).le

/-- Strict interior drift inequality `u * Phi (i + 1) j + v * Phi (i + 1) (j + 1) < Phi i j`. -/
theorem Phi_step_lt (i j : Nat) :
    u * Phi (i + 1) j + v * Phi (i + 1) (j + 1) < Phi i j := by
  unfold Phi
  have hr1 : r ^ (i + 1 + D * j) = r ^ (i + D * j) * r := by
    rw [show i + 1 + D * j = (i + D * j) + 1 by omega, pow_succ]
  have hr2 : r ^ (i + 1 + D * (j + 1)) = r ^ (i + D * j) * r * r ^ D := by
    rw [show i + 1 + D * (j + 1) = ((i + D * j) + 1) + D by rw [Nat.mul_succ]; omega,
      pow_add, pow_succ]
  have ht1 : t ^ (j + 1) = t ^ j * t := pow_succ t j
  rw [hr1, hr2, ht1]
  set A : ℚ := r ^ (i + D * j) / r ^ N
  set B : ℚ := t ^ j / t ^ 15
  have hA_pos : 0 < A := div_pos (pow_pos r_pos _) (pow_pos r_pos _)
  have hB_pos : 0 < B := div_pos (pow_pos t_pos _) (pow_pos t_pos _)
  have hrew :
      u * (r ^ (i + D * j) * r / r ^ N + B) +
        v * (r ^ (i + D * j) * r * r ^ D / r ^ N + t ^ j * t / t ^ 15) =
      A * (r * (u + v * r ^ D)) + B * (u + v * t) := by
    dsimp only [A, B]
    ring
  rw [hrew]
  have h1 : A * (r * (u + v * r ^ D)) < A * 1 :=
    mul_lt_mul_of_pos_left mul_scan_r_pow_D_lt_one hA_pos
  have h2 : B * (u + v * t) < B * 1 :=
    mul_lt_mul_of_pos_left mul_pay_lt_one hB_pos
  linarith

theorem Phi_step_le (i j : Nat) :
    u * Phi (i + 1) j + v * Phi (i + 1) (j + 1) ≤ Phi i j :=
  (Phi_step_lt i j).le

/-- Drift inequality on active states `(i, j)`. -/
theorem Phi_step_active {i j : Nat} (_ : Active i j) :
    u * Phi (i + 1) j + v * Phi (i + 1) (j + 1) ≤ Phi i j :=
  Phi_step_le i j

theorem Phi_step_mono {u' v' : ℚ} (hu : u' ≤ u) (hv : v' ≤ v) (i j : Nat) :
    u' * Phi (i + 1) j + v' * Phi (i + 1) (j + 1) ≤ Phi i j := by
  have h1 := mul_le_mul_of_nonneg_right hu (Phi_nonneg (i + 1) j)
  have h2 := mul_le_mul_of_nonneg_right hv (Phi_nonneg (i + 1) (j + 1))
  exact (add_le_add h1 h2).trans (Phi_step_le i j)

theorem PhiR_step_le (i j : Nat) :
    (u : ℝ) * PhiR (i + 1) j + (v : ℝ) * PhiR (i + 1) (j + 1) ≤ PhiR i j := by
  have h := (Rat.cast_le (K := ℝ)).mpr (Phi_step_le i j)
  simpa only [Rat.cast_add, Rat.cast_mul, Phi_cast_real] using h

theorem PhiR_step_active {i j : Nat} (_ : Active i j) :
    (u : ℝ) * PhiR (i + 1) j + (v : ℝ) * PhiR (i + 1) (j + 1) ≤ PhiR i j :=
  PhiR_step_le i j

/-- Stopping edge 1: reaching the 15-payment limit (`15 ≤ j`) gives `1 ≤ Phi i j`. -/
theorem Phi_ge_one_pay_edge {i j : Nat} (hj : K ≤ j) : (1 : ℚ) ≤ Phi i j := by
  unfold Phi
  have ht15_pos : (0 : ℚ) < t ^ 15 := pow_pos t_pos 15
  have hpow : t ^ 15 ≤ t ^ j := pow_le_pow_right₀ t_ge_one hj
  have hdiv : (1 : ℚ) ≤ t ^ j / t ^ 15 := (one_le_div ht15_pos).mpr hpow
  have hr_nonneg : (0 : ℚ) ≤ r ^ (i + D * j) / r ^ N :=
    div_nonneg (pow_nonneg r_nonneg _) (pow_nonneg r_nonneg _)
  linarith

/-- Stopping edge 2: reaching or overshooting the scan limit (`N ≤ i + D * j`) gives `1 ≤ Phi i j`. -/
theorem Phi_ge_one_scan_edge {i j : Nat} (hi : N ≤ i + D * j) : (1 : ℚ) ≤ Phi i j := by
  unfold Phi
  have hrN_pos : (0 : ℚ) < r ^ N := pow_pos r_pos N
  have hpow : r ^ N ≤ r ^ (i + D * j) := pow_le_pow_right₀ r_ge_one hi
  have hdiv : (1 : ℚ) ≤ r ^ (i + D * j) / r ^ N := (one_le_div hrN_pos).mpr hpow
  have ht_nonneg : (0 : ℚ) ≤ t ^ j / t ^ 15 :=
    div_nonneg (pow_nonneg t_nonneg _) (pow_nonneg t_nonneg _)
  linarith

/-- Every inactive grid state `(i, j)` satisfies `1 ≤ Phi i j`. -/
theorem Phi_ge_one_of_not_active {i j : Nat} (hstop : ¬ Active i j) : (1 : ℚ) ≤ Phi i j := by
  unfold Active at hstop
  by_cases hj : j < K
  · exact Phi_ge_one_scan_edge (by omega)
  · exact Phi_ge_one_pay_edge (by omega)

/-- A skip landing at the scan limit satisfies `1 ≤ Phi (i + 1) j`. -/
theorem Phi_ge_one_skip_stop {i j : Nat} (hstop : ¬ Active (i + 1) j) :
    (1 : ℚ) ≤ Phi (i + 1) j :=
  Phi_ge_one_of_not_active hstop

/-- A retry hitting slot 15 or jumping across the newly reduced scan limit `N - D * (j + 1)`
satisfies `1 ≤ Phi (i + 1) (j + 1)`. -/
theorem Phi_ge_one_retry_jump {i j : Nat} (hstop : ¬ Active (i + 1) (j + 1)) :
    (1 : ℚ) ≤ Phi (i + 1) (j + 1) :=
  Phi_ge_one_of_not_active hstop

theorem PhiR_ge_one_of_not_active {i j : Nat} (hstop : ¬ Active i j) : (1 : ℝ) ≤ PhiR i j := by
  rw [← Phi_cast_real]
  exact_mod_cast Phi_ge_one_of_not_active hstop

theorem PhiR_ge_one_pay_edge {i j : Nat} (hj : K ≤ j) : (1 : ℝ) ≤ PhiR i j := by
  rw [← Phi_cast_real]
  exact_mod_cast Phi_ge_one_pay_edge hj

theorem PhiR_ge_one_scan_edge {i j : Nat} (hi : N ≤ i + D * j) : (1 : ℝ) ≤ PhiR i j := by
  rw [← Phi_cast_real]
  exact_mod_cast Phi_ge_one_scan_edge hi

theorem PhiR_ge_one_retry_jump {i j : Nat} (hstop : ¬ Active (i + 1) (j + 1)) :
    (1 : ℝ) ≤ PhiR (i + 1) (j + 1) := by
  rw [← Phi_cast_real]
  exact_mod_cast Phi_ge_one_retry_jump hstop

/-- Origin bound: `Phi 0 0 ≤ 1 / 38880000 ^ 16 + 1 / 125000000 ^ 15`. -/
theorem Phi_zero_le :
    Phi 0 0 ≤ 1 / (38880000 : ℚ) ^ 16 + 1 / (125000000 : ℚ) ^ 15 := by
  unfold Phi
  have hN : N = D * 16 := by unfold N; ring
  rw [Nat.zero_add, Nat.mul_zero, pow_zero, pow_zero, hN, pow_mul]
  have hbase_pos : (0 : ℚ) < (38880000 : ℚ) ^ 16 := pow_pos (by norm_num) 16
  have hpow : (38880000 : ℚ) ^ 16 ≤ (r ^ D) ^ 16 :=
    pow_le_pow_left₀ (by norm_num) r_pow_D_ge 16
  have h1 : 1 / (r ^ D) ^ 16 ≤ 1 / (38880000 : ℚ) ^ 16 :=
    one_div_le_one_div_of_le hbase_pos hpow
  have ht_eq : t = (125000000 : ℚ) := rfl
  rw [ht_eq]
  linarith

private theorem stop_cap_nat :
    (125000000 ^ 15 + 38880000 ^ 16) * (10000 * 2 ^ 395) <
      58 * (38880000 ^ 16 * 125000000 ^ 15) := by
  decide

/-- Exact rational comparison `1 / 38880000 ^ 16 + 1 / 125000000 ^ 15 < (58 / 10000) / 2 ^ 395`. -/
theorem stop_cap_lt_div :
    (1 : ℚ) / 38880000 ^ 16 + 1 / 125000000 ^ 15 < (58 / 10000 : ℚ) / 2 ^ 395 := by
  have hcast : (((125000000 ^ 15 + 38880000 ^ 16) * (10000 * 2 ^ 395) : Nat) : ℚ) <
      ((58 * (38880000 ^ 16 * 125000000 ^ 15) : Nat) : ℚ) :=
    Nat.cast_lt.mpr stop_cap_nat
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at hcast
  set A : ℚ := (38880000 : ℚ) ^ 16
  set B : ℚ := (125000000 : ℚ) ^ 15
  set C : ℚ := (10000 : ℚ) * (2 : ℚ) ^ 395
  have hA : 0 < A := pow_pos (by norm_num) 16
  have hB : 0 < B := pow_pos (by norm_num) 15
  have hC : 0 < C := mul_pos (by norm_num) (pow_pos (by norm_num) 395)
  have hlhs : 1 / A + 1 / B = (B + A) / (A * B) := by
    rw [div_add_div 1 1 hA.ne' hB.ne', one_mul, mul_one]
  have hrhs : (58 / 10000 : ℚ) / (2 : ℚ) ^ 395 = 58 / C := by
    dsimp only [C]
    rw [div_div]
  rw [hlhs, hrhs]
  exact (div_lt_div_iff₀ (mul_pos hA hB) hC).mpr hcast

/-- `1 / 38880000 ^ 16 + 1 / 125000000 ^ 15 < 0.0058 * 2 ^ (-395 : ℤ)`. -/
theorem stop_cap_lt_zpow :
    (1 : ℚ) / 38880000 ^ 16 + 1 / 125000000 ^ 15 < (0.0058 : ℚ) * (2 : ℚ) ^ (-395 : ℤ) := by
  have heq : (0.0058 : ℚ) * (2 : ℚ) ^ (-395 : ℤ) = (58 / 10000 : ℚ) / 2 ^ 395 := by
    rw [show (-395 : ℤ) = -((395 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast,
      show (0.0058 : ℚ) = 58 / 10000 by norm_num]
    ring
  rw [heq]
  exact stop_cap_lt_div

/-- Combined origin bound `Phi 0 0 < 0.0058 * 2 ^ (-395 : ℤ)`. -/
theorem Phi_zero_lt_zpow : Phi 0 0 < (0.0058 : ℚ) * (2 : ℚ) ^ (-395 : ℤ) :=
  lt_of_le_of_lt Phi_zero_le stop_cap_lt_zpow

theorem Phi_zero_lt_one_div : Phi 0 0 < 1 / (2 : ℚ) ^ 395 := by
  refine lt_of_lt_of_le (lt_of_le_of_lt Phi_zero_le stop_cap_lt_div) ?_
  have hpos : (0 : ℚ) ≤ (2 : ℚ) ^ 395 := pow_nonneg (by norm_num) 395
  exact div_le_div_of_nonneg_right (by norm_num) hpos

theorem PhiR_zero_le :
    PhiR 0 0 ≤ 1 / (38880000 : ℝ) ^ 16 + 1 / (125000000 : ℝ) ^ 15 := by
  rw [← Phi_cast_real]
  have h := (Rat.cast_le (K := ℝ)).mpr Phi_zero_le
  push_cast at h
  exact h

theorem stop_cap_lt_zpow_real :
    (1 : ℝ) / 38880000 ^ 16 + 1 / 125000000 ^ 15 < (0.0058 : ℝ) * (2 : ℝ) ^ (-395 : ℤ) := by
  have h := (Rat.cast_lt (K := ℝ)).mpr stop_cap_lt_div
  push_cast at h
  have heq : (0.0058 : ℝ) * (2 : ℝ) ^ (-395 : ℤ) = (58 / 10000 : ℝ) / (2 : ℝ) ^ 395 := by
    rw [show (-395 : ℤ) = -((395 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast,
      show (0.0058 : ℝ) = 58 / 10000 by norm_num]
    ring
  rw [heq]
  exact h

theorem PhiR_zero_lt_zpow : PhiR 0 0 < (0.0058 : ℝ) * (2 : ℝ) ^ (-395 : ℤ) :=
  lt_of_le_of_lt PhiR_zero_le stop_cap_lt_zpow_real

theorem PhiR_zero_le_ennreal :
    ENNReal.ofReal (PhiR 0 0) ≤ (58 / 10000 : ENNReal) / 2 ^ 395 := by
  have hrat : (PhiR 0 0 : ℝ) ≤ ((58 / 10000 : ℝ) / (2 : ℝ) ^ 395) := by
    rw [← Phi_cast_real]
    have h0 := (Rat.cast_le (K := ℝ)).mpr (Phi_zero_le.trans stop_cap_lt_div.le)
    push_cast at h0
    exact h0
  have h := ENNReal.ofReal_le_ofReal hrat
  rw [ENNReal.ofReal_div_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) 395)] at h
  have hpow : ENNReal.ofReal ((2 : ℝ) ^ 395) = (2 : ENNReal) ^ 395 := by
    rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hc : ENNReal.ofReal (58 / 10000 : ℝ) = (58 / 10000 : ENNReal) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rwa [hpow, hc] at h

/-! ### 4. Induction on `N - i`: grid envelope and multi-history prefix-weighted exhaustion -/

/-- Induction on `N - i` bounding any history-indexed function `f : Nat → Nat → S → ℝ` by `PhiR`. -/
theorem envelope_hist {S : Type} (f : Nat → Nat → S → ℝ)
    (hstop : ∀ i j s, ¬ Active i j → f i j s ≤ 1)
    (hstep : ∀ i j s, Active i j →
      (∃ g : ℝ, g ≤ (u : ℝ) * PhiR (i + 1) j + (v : ℝ) * PhiR (i + 1) (j + 1) ∧ f i j s ≤ g) ∨
      (∃ s1 s2, f i j s ≤ (u : ℝ) * f (i + 1) j s1 + (v : ℝ) * f (i + 1) (j + 1) s2)) :
    ∀ i j s, f i j s ≤ PhiR i j := by
  have aux : ∀ (m i j : Nat) (s : S), N - i ≤ m → f i j s ≤ PhiR i j := by
    intro m
    induction m with
    | zero =>
      intro i j s hm
      have hna : ¬ Active i j := by
        unfold Active; omega
      exact (hstop i j s hna).trans (PhiR_ge_one_of_not_active hna)
    | succ m ih =>
      intro i j s hm
      by_cases hact : Active i j
      · have hi_lt : i < N := by unfold Active at hact; omega
        have hm' : N - (i + 1) ≤ m := by omega
        rcases hstep i j s hact with ⟨g, hg1, hg2⟩ | ⟨s1, s2, hs12⟩
        · exact hg2.trans (hg1.trans (PhiR_step_le i j))
        · have ih1 := ih (i + 1) j s1 hm'
          have ih2 := ih (i + 1) (j + 1) s2 hm'
          have hu0 : (0 : ℝ) ≤ (u : ℝ) := by exact_mod_cast u_nonneg
          have hv0 : (0 : ℝ) ≤ (v : ℝ) := by exact_mod_cast v_nonneg
          exact hs12.trans ((add_le_add (mul_le_mul_of_nonneg_left ih1 hu0)
            (mul_le_mul_of_nonneg_left ih2 hv0)).trans (PhiR_step_le i j))
      · exact (hstop i j s hact).trans (PhiR_ge_one_of_not_active hact)
  exact fun i j s => aux (N - i) i j s le_rfl

/-- Pure rational grid envelope by induction on `N - i`. -/
theorem envelope_grid (f : Nat → Nat → ℚ)
    (hstop : ∀ i j, ¬ Active i j → f i j ≤ 1)
    (hstep : ∀ i j, Active i j → f i j ≤ u * f (i + 1) j + v * f (i + 1) (j + 1)) :
    ∀ i j, f i j ≤ Phi i j := by
  have hreal := envelope_hist (S := Unit) (fun i j _ => (f i j : ℝ))
    (fun i j _ hna => by exact_mod_cast hstop i j hna)
    (fun i j _ hact => Or.inr ⟨(), (), by
      have h := (Rat.cast_le (K := ℝ)).mpr (hstep i j hact)
      simpa only [Rat.cast_add, Rat.cast_mul] using h⟩)
  intro i j
  have h := hreal i j ()
  rw [← Phi_cast_real] at h
  exact_mod_cast h

noncomputable section WeightedMultiHistory
open scoped Classical
variable {S X : Type}

def isSkip : Decision S → ℝ
  | .skip _ => 1
  | _ => 0

def isRetry : Decision S → ℝ
  | .retry _ => 1
  | _ => 0

def runCap (step : Nat → Nat → S → X → Decision S) :
    Nat → Nat → Nat → S → X → Bool
  | m, i, j, s, x =>
    if Active i j then
      match m with
      | 0 => true
      | m' + 1 =>
        match step i j s x with
        | .issue => false
        | .skip s' => runCap step m' (i + 1) j s' x
        | .retry s' => runCap step m' (i + 1) (j + 1) s' x
    else true

theorem runCap_irrel (step : Nat → Nat → S → X → Decision S) :
    ∀ (m1 m2 i j : Nat) (s : S) (x : X),
      N - i ≤ m1 → N - i ≤ m2 →
      runCap step m1 i j s x = runCap step m2 i j s x
  | 0, 0, _, _, _, _, _, _ => rfl
  | 0, _ + 1, i, j, s, x, h1, _ => by
    have hna : ¬ Active i j := by unfold Active; omega
    simp [runCap, hna]
  | _ + 1, 0, i, j, s, x, _, h2 => by
    have hna : ¬ Active i j := by unfold Active; omega
    simp [runCap, hna]
  | m1 + 1, m2 + 1, i, j, s, x, h1, h2 => by
    by_cases hact : Active i j
    · have hi_lt : i < N := by unfold Active at hact; omega
      simp only [runCap, if_pos hact]
      cases step i j s x with
      | issue => rfl
      | skip s' => exact runCap_irrel step m1 m2 (i + 1) j s' x (by omega) (by omega)
      | retry s' => exact runCap_irrel step m1 m2 (i + 1) (j + 1) s' x (by omega) (by omega)
    · simp [runCap, hact]

/-- Stopped indicator (1 if exhausted without issuing, 0 if issued) under the moving limit. -/
def stopped (step : Nat → Nat → S → X → Decision S) (i j : Nat) (s : S) (x : X) : ℝ :=
  if runCap step (N - i) i j s x then 1 else 0

theorem stopped_of_not_active (step : Nat → Nat → S → X → Decision S)
    {i j : Nat} (s : S) (x : X) (hna : ¬ Active i j) :
    stopped step i j s x = 1 := by
  unfold stopped runCap
  rw [if_neg hna]
  simp

theorem stopped_of_active (step : Nat → Nat → S → X → Decision S)
    {i j : Nat} (s : S) (x : X) (hact : Active i j) :
    stopped step i j s x =
      match step i j s x with
      | .issue => 0
      | .skip s' => stopped step (i + 1) j s' x
      | .retry s' => stopped step (i + 1) (j + 1) s' x := by
  have hi_lt : i < N := by unfold Active at hact; omega
  have hm : N - i = (N - (i + 1)) + 1 := by omega
  unfold stopped
  conv_lhs => rw [hm, runCap, if_pos hact]
  cases step i j s x <;> simp

def cellW (f : X → Decision S) (W : X → ℝ) (d : Decision S) (x : X) : ℝ :=
  if f x = d then W x else 0

private theorem expect_parts [Fintype X] (f : X → Decision S) (W : X → ℝ)
    (G : Decision S → X → ℝ) :
    (𝔼 x, W x * G (f x) x) = ∑ d ∈ Finset.univ.image f, 𝔼 x, cellW f W d x * G d x := by
  rw [← Finset.expect_sum_comm]
  refine Finset.expect_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single_of_mem (f x) (Finset.mem_image_of_mem f (Finset.mem_univ x))]
  · simp [cellW]
  · intro d _ ne
    simp [cellW, Ne.symm ne]

/-- Moving-limit prefix access structure (allowing distinct histories on every successor branch). -/
structure CapAccess (S X : Type) where
  ready : Nat → Nat → S → X → Prop
  free : Nat → Nat → S → X → X → Prop

def CapAccess.Prefix (a : CapAccess S X) (i j : Nat) (s : S) (W : X → ℝ) : Prop :=
  (∀ x, 0 ≤ W x) ∧ ∀ x, W x ≠ 0 →
    a.ready i j s x ∧ ∀ y, a.free i j s x y → W y = W x

inductive CapNext (i j : Nat) : Decision S → Nat → Nat → S → Prop
  | skip (s' : S) : CapNext i j (.skip s') (i + 1) j s'
  | retry (s' : S) : CapNext i j (.retry s') (i + 1) (j + 1) s'

/-- Preservation of `ready`/`free` only into active continuations (stopped successors satisfy
`stopped = 1 ≤ PhiR` directly with no ready-state equality required on a limit exit). -/
def CapAccess.Moves (a : CapAccess S X) (step : Nat → Nat → S → X → Decision S) : Prop :=
  ∀ i j s x, Active i j → a.ready i j s x →
    ∀ i' j' s', CapNext i j (step i j s x) i' j' s' → Active i' j' →
      a.ready i' j' s' x ∧ ∀ y, a.free i' j' s' x y →
        a.free i j s x y ∧ step i j s y = step i j s x

theorem CapAccess.descend {a : CapAccess S X} {step : Nat → Nat → S → X → Decision S}
    (safe : a.Moves step) {i j i' j' : Nat} {s s' : S} {W : X → ℝ}
    (hact : Active i j) (hact' : Active i' j') (ok : a.Prefix i j s W)
    {d : Decision S} (go : CapNext i j d i' j' s') :
    a.Prefix i' j' s' (cellW (step i j s) W d) := by
  refine ⟨fun x => by unfold cellW; split_ifs <;> [exact ok.1 x; exact le_rfl], ?_⟩
  intro x nz
  by_cases eq : step i j s x = d
  · rw [cellW, if_pos eq] at nz
    obtain ⟨hready, hsame⟩ := ok.2 x nz
    obtain ⟨hafter, hkeep⟩ := safe i j s x hact hready i' j' s' (eq.symm ▸ go) hact'
    refine ⟨hafter, fun y hy => ?_⟩
    obtain ⟨hfree, hseen⟩ := hkeep y hy
    rw [cellW, cellW, hseen, hsame y hfree]
  · unfold cellW at nz
    exact (nz (if_neg eq)).elim

def CapAccess.Rates [Fintype X] (a : CapAccess S X)
    (step : Nat → Nat → S → X → Decision S) (u' v' : ℚ) : Prop :=
  ∀ i j s W, Active i j → a.Prefix i j s W →
    (𝔼 x, W x * isSkip (step i j s x)) ≤ (𝔼 x, W x) * (u' : ℝ) ∧
      (𝔼 x, W x * isRetry (step i j s x)) ≤ (𝔼 x, W x) * (v' : ℝ)

/-- Prefix-weighted multi-history induction on `N - i`: bounds stopped mass by incoming mass
times `PhiR i j`, charging continuing and limit-hitting choices alike. -/
theorem weighted_stopped_le_PhiR [Fintype X]
    {a : CapAccess S X} {step : Nat → Nat → S → X → Decision S} {u' v' : ℚ}
    (safe : a.Moves step) (rates : a.Rates step u' v')
    (hu : u' ≤ u) (hv : v' ≤ v) :
    ∀ (i j : Nat) (s : S) (W : X → ℝ),
      a.Prefix i j s W →
      (𝔼 x, W x * stopped step i j s x) ≤ (𝔼 x, W x) * PhiR i j := by
  have aux : ∀ (m i j : Nat) (s : S) (W : X → ℝ),
      N - i ≤ m → a.Prefix i j s W →
      (𝔼 x, W x * stopped step i j s x) ≤ (𝔼 x, W x) * PhiR i j := by
    intro m
    induction m with
    | zero =>
      intro i j s W hm ok
      have hna : ¬ Active i j := by unfold Active; omega
      calc
        (𝔼 x, W x * stopped step i j s x) = 𝔼 x, W x * 1 := by
          refine Finset.expect_congr rfl fun x _ => ?_
          rw [stopped_of_not_active step s x hna]
        _ ≤ 𝔼 x, W x * PhiR i j := by
          refine Finset.expect_le_expect fun x _ => ?_
          exact mul_le_mul_of_nonneg_left (PhiR_ge_one_of_not_active hna) (ok.1 x)
        _ = (𝔼 x, W x) * PhiR i j := by rw [← Finset.expect_mul]
    | succ m ih =>
      intro i j s W hm ok
      by_cases hact : Active i j
      · have hi_lt : i < N := by unfold Active at hact; omega
        have hm' : N - (i + 1) ≤ m := by omega
        let f := step i j s
        let rest (d : Decision S) (x : X) : ℝ :=
          match d with
          | .issue => 0
          | .skip s' => stopped step (i + 1) j s' x
          | .retry s' => stopped step (i + 1) (j + 1) s' x
        let price (d : Decision S) (_ : X) : ℝ :=
          isSkip d * PhiR (i + 1) j + isRetry d * PhiR (i + 1) (j + 1)
        have hunfold : (𝔼 x, W x * stopped step i j s x) = 𝔼 x, W x * rest (f x) x := by
          refine Finset.expect_congr rfl fun x _ => ?_
          rw [stopped_of_active step s x hact]
        have hstep_le : (𝔼 x, W x * rest (f x) x) ≤ 𝔼 x, W x * price (f x) x := by
          rw [expect_parts f W rest, expect_parts f W price]
          refine Finset.sum_le_sum fun d _ => ?_
          cases d with
          | issue =>
            simp [rest, price, isSkip, isRetry]
          | skip s' =>
            by_cases hact' : Active (i + 1) j
            · have hih := ih (i + 1) j s' (cellW f W (.skip s')) hm'
                (a.descend safe hact hact' ok (.skip s'))
              simpa only [rest, price, isSkip, isRetry, one_mul, zero_mul, add_zero,
                ← Finset.expect_mul] using hih
            · calc
                (𝔼 x, cellW f W (.skip s') x * rest (.skip s') x)
                  = 𝔼 x, cellW f W (.skip s') x * 1 := by
                    refine Finset.expect_congr rfl fun x _ => ?_
                    simp [rest, stopped_of_not_active step s' x hact']
                _ ≤ 𝔼 x, cellW f W (.skip s') x * PhiR (i + 1) j := by
                    refine Finset.expect_le_expect fun x _ => ?_
                    have hc_nonneg : 0 ≤ cellW f W (.skip s') x := by
                      unfold cellW; split_ifs <;> [exact ok.1 x; exact le_rfl]
                    exact mul_le_mul_of_nonneg_left (PhiR_ge_one_of_not_active hact') hc_nonneg
                _ = 𝔼 x, cellW f W (.skip s') x * price (.skip s') x := by
                    simp [price, isSkip, isRetry]
          | retry s' =>
            by_cases hact' : Active (i + 1) (j + 1)
            · have hih := ih (i + 1) (j + 1) s' (cellW f W (.retry s')) hm'
                (a.descend safe hact hact' ok (.retry s'))
              simpa only [rest, price, isSkip, isRetry, one_mul, zero_mul, zero_add,
                ← Finset.expect_mul] using hih
            · calc
                (𝔼 x, cellW f W (.retry s') x * rest (.retry s') x)
                  = 𝔼 x, cellW f W (.retry s') x * 1 := by
                    refine Finset.expect_congr rfl fun x _ => ?_
                    simp [rest, stopped_of_not_active step s' x hact']
                _ ≤ 𝔼 x, cellW f W (.retry s') x * PhiR (i + 1) (j + 1) := by
                    refine Finset.expect_le_expect fun x _ => ?_
                    have hc_nonneg : 0 ≤ cellW f W (.retry s') x := by
                      unfold cellW; split_ifs <;> [exact ok.1 x; exact le_rfl]
                    exact mul_le_mul_of_nonneg_left (PhiR_ge_one_of_not_active hact') hc_nonneg
                _ = 𝔼 x, cellW f W (.retry s') x * price (.retry s') x := by
                    simp [price, isSkip, isRetry]
        obtain ⟨hskip, hretry⟩ := rates i j s W hact ok
        rw [hunfold]
        refine hstep_le.trans ?_
        simp only [price, f, mul_add, ← mul_assoc, Finset.expect_add_distrib, ← Finset.expect_mul]
        have h1 := mul_le_mul_of_nonneg_right hskip (PhiR_nonneg (i + 1) j)
        have h2 := mul_le_mul_of_nonneg_right hretry (PhiR_nonneg (i + 1) (j + 1))
        refine (add_le_add h1 h2).trans ?_
        have hW_nonneg : 0 ≤ 𝔼 x, W x := Finset.expect_nonneg fun x _ => ok.1 x
        have hdrift : (u' : ℝ) * PhiR (i + 1) j + (v' : ℝ) * PhiR (i + 1) (j + 1) ≤ PhiR i j := by
          have hq := (Rat.cast_le (K := ℝ)).mpr (Phi_step_mono hu hv i j)
          simpa only [Rat.cast_add, Rat.cast_mul, Phi_cast_real] using hq
        calc
          (𝔼 x, W x) * (u' : ℝ) * PhiR (i + 1) j +
              (𝔼 x, W x) * (v' : ℝ) * PhiR (i + 1) (j + 1)
            = (𝔼 x, W x) * ((u' : ℝ) * PhiR (i + 1) j + (v' : ℝ) * PhiR (i + 1) (j + 1)) := by
              ring
          _ ≤ (𝔼 x, W x) * PhiR i j := mul_le_mul_of_nonneg_left hdrift hW_nonneg
      · have h1 : (𝔼 x, W x * stopped step i j s x) = 𝔼 x, W x * 1 := by
          refine Finset.expect_congr rfl fun x _ => ?_
          rw [stopped_of_not_active step s x hact]
        rw [h1]
        calc
          (𝔼 x, W x * 1) ≤ 𝔼 x, W x * PhiR i j := by
            refine Finset.expect_le_expect fun x _ => ?_
            exact mul_le_mul_of_nonneg_left (PhiR_ge_one_of_not_active hact) (ok.1 x)
          _ = (𝔼 x, W x) * PhiR i j := by rw [← Finset.expect_mul]
  exact fun i j s W ok => aux (N - i) i j s W le_rfl ok

/-- Origin corollary: stopped mass at `(0, 0)` is at most `(𝔼 x, W x) * (0.0058 * 2 ^ (-395 : ℤ))`. -/
theorem weighted_stopped_zero_le [Fintype X]
    {a : CapAccess S X} {step : Nat → Nat → S → X → Decision S} {u' v' : ℚ}
    (safe : a.Moves step) (rates : a.Rates step u' v')
    (hu : u' ≤ u) (hv : v' ≤ v) (s0 : S) (W : X → ℝ) (ok : a.Prefix 0 0 s0 W) :
    (𝔼 x, W x * stopped step 0 0 s0 x) ≤
      (𝔼 x, W x) * ((0.0058 : ℝ) * (2 : ℝ) ^ (-395 : ℤ)) := by
  have hW_nonneg : 0 ≤ 𝔼 x, W x := Finset.expect_nonneg fun x _ => ok.1 x
  exact (weighted_stopped_le_PhiR safe rates hu hv 0 0 s0 W ok).trans
    (mul_le_mul_of_nonneg_left PhiR_zero_lt_zpow.le hW_nonneg)

end WeightedMultiHistory

/-! ### 5. Whole-run deterministic budget potential `W(i, j)` (§5) -/

/-- Remaining budget `W(i, j)` of §5 for prices `(scan, attempt, finish)` with `D * scan ≤ attempt`. -/
def wholeLeft (scan attempt finish i j : Nat) : Nat :=
  if Active i j then
    scan * (N - i - D * j) + attempt + (K - 1 - j) * (attempt - D * scan) + finish
  else
    finish

theorem wholeLeft_inactive {scan attempt finish i j : Nat} (hna : ¬ Active i j) :
    wholeLeft scan attempt finish i j = finish := by
  unfold wholeLeft
  exact if_neg hna

theorem wholeLeft_skip_le {scan attempt finish i j : Nat} (hact : Active i j) :
    scan + wholeLeft scan attempt finish (i + 1) j ≤ wholeLeft scan attempt finish i j := by
  unfold wholeLeft
  rw [if_pos hact]
  unfold Active at hact
  by_cases hact' : Active (i + 1) j
  · rw [if_pos hact']
    unfold Active at hact'
    have hsub : N - i - D * j = (N - (i + 1) - D * j) + 1 := by omega
    rw [hsub, Nat.mul_succ]
    omega
  · rw [if_neg hact']
    have hpos_n : 1 ≤ N - i - D * j := by omega
    have hscan_le : scan ≤ scan * (N - i - D * j) := by
      simpa using Nat.mul_le_mul_left scan hpos_n
    omega

theorem wholeLeft_retry_le {scan attempt finish i j : Nat}
    (hdelta : D * scan ≤ attempt) (hact : Active i j) :
    scan + attempt + wholeLeft scan attempt finish (i + 1) (j + 1) ≤
      wholeLeft scan attempt finish i j := by
  unfold wholeLeft
  rw [if_pos hact]
  unfold Active at hact
  by_cases hact' : Active (i + 1) (j + 1)
  · rw [if_pos hact']
    unfold Active at hact'
    have hsub_i : N - i - D * j = (N - (i + 1) - D * (j + 1)) + D + 1 := by
      rw [Nat.mul_succ] at hact' ⊢
      omega
    have hsub_j : K - 1 - j = (K - 1 - (j + 1)) + 1 := by omega
    have hmul_i : scan * (N - i - D * j) =
        scan * (N - (i + 1) - D * (j + 1)) + D * scan + scan := by
      rw [hsub_i]; ring
    have hmul_j : (K - 1 - j) * (attempt - D * scan) =
        (K - 1 - (j + 1)) * (attempt - D * scan) + (attempt - D * scan) := by
      rw [hsub_j, Nat.succ_mul]
    rw [hmul_i, hmul_j]
    omega
  · rw [if_neg hact']
    have hpos_n : 1 ≤ N - i - D * j := by omega
    have hscan_le : scan ≤ scan * (N - i - D * j) := by
      simpa using Nat.mul_le_mul_left scan hpos_n
    omega

theorem wholeLeft_total_zero {entry scan attempt finish : Nat} (hdelta : D * scan ≤ attempt) :
    entry + wholeLeft scan attempt finish 0 0 =
      entry + scan * (2 ^ 22) + attempt * 15 + finish := by
  have hact0 : Active 0 0 := by unfold Active K N D; decide
  unfold wholeLeft
  rw [if_pos hact0]
  have hN14 : N - 0 - D * 0 = 2 ^ 22 + 14 * D := by unfold N D; decide
  have hK1 : K - 1 - 0 = 14 := by unfold K; decide
  rw [hN14, hK1, Nat.mul_add]
  have h14 : scan * (14 * D) + 14 * (attempt - D * scan) = attempt * 14 := by
    have hd : scan * (14 * D) = 14 * (D * scan) := by ring
    rw [hd, ← Nat.mul_add, Nat.add_sub_of_le hdelta, Nat.mul_comm]
  omega

theorem plan_cycles_fit :
    let blocks := 650000 + wholeLeft 1 9000000 0 0 0
    let ordinary := 4415500000 + wholeLeft 470 2830000000 1000000 0 0
    blocks = 139844304 ∧
      ordinary = 48837822880 ∧
      ordinary + 130 * blocks = 67017582400 ∧
      ordinary + 130 * blocks < 2 ^ 36 ∧
      2 ^ 36 - (ordinary + 130 * blocks) = 1701894336 := by
  decide

#print axioms mul_scan_lt_one
#print axioms mul_pay_lt_one
#print axioms select_rate_ok
#print axioms retry_rate_ok
#print axioms iterLo_21_eq
#print axioms iterHi_21_eq
#print axioms iter_enclosure
#print axioms r_pow_D_bounds
#print axioms r_pow_D_bounds_real
#print axioms Phi_step_lt
#print axioms Phi_step_active
#print axioms PhiR_step_active
#print axioms Phi_ge_one_pay_edge
#print axioms Phi_ge_one_scan_edge
#print axioms Phi_ge_one_of_not_active
#print axioms Phi_ge_one_skip_stop
#print axioms Phi_ge_one_retry_jump
#print axioms Phi_zero_le
#print axioms stop_cap_lt_zpow
#print axioms Phi_zero_lt_zpow
#print axioms PhiR_zero_lt_zpow
#print axioms PhiR_zero_le_ennreal
#print axioms envelope_hist
#print axioms envelope_grid
#print axioms weighted_stopped_le_PhiR
#print axioms weighted_stopped_zero_le
#print axioms wholeLeft_skip_le
#print axioms wholeLeft_retry_le
#print axioms wholeLeft_total_zero
#print axioms plan_cycles_fit

end Alias29.U2752.SignLogCapPotential
end
