import Uniform2753ScreenCensus
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-!
Reprice the four Uniform2753Bridge stages with the count screen. The offer
counts, loss terms and carry factors are unchanged. The new probabilities use
the cardinalities proved in Uniform2753ScreenCensus. This file is independent
of the excluded search tables.
-/

namespace Uniform2753.CountScreen
namespace Rates

/-- Round each squaring up, keeping denominators small even for a million offers. -/
def roundUp (x : ℚ) : ℚ := (⌈x * 2^80⌉ : ℤ) / (2^80 : ℚ)

theorem le_roundUp (x : ℚ) : x ≤ roundUp x := by
  rw [roundUp, le_div_iff₀ (by norm_num : (0 : ℚ) < 2^80)]
  exact Int.le_ceil _

def powUpper (x : ℚ) : ℕ → ℕ → ℚ
  | 0, _ => 1
  | k+1, n => roundUp (x ^ (n % 2) * (powUpper x k (n / 2)) ^ 2)

theorem pow_le_upper (x : ℚ) (hx : 0 ≤ x) (k n : ℕ) (hn : n < 2^k) :
    x ^ n ≤ powUpper x k n := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    simp [this, powUpper]
  | succ k ih =>
    have half : n / 2 < 2 ^ k := (Nat.div_lt_iff_lt_mul (by decide)).mpr
      (by rwa [pow_succ] at hn)
    rw [powUpper]
    refine le_trans ?_ (le_roundUp _)
    conv_lhs =>
      rw [← Nat.mod_add_div n 2, pow_add, mul_comm 2, pow_mul]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (pow_nonneg hx _) (ih _ half) 2) (pow_nonneg hx _)

-- Alt131.KH, ZR, B and ER. Uniform2753Bridge supplies the stage inputs.
def hits : ℕ := 2^24 / 131
def z : ℚ := 1 + 29613885 / 10^13
def bits : ℕ → ℕ | 0 => 19 | 1 => 23 | 2 => 28 | _ => 34
def loss : ℕ → ℚ
  | 0 => 39 / 2^36 + 1 / 2^80
  | 1 => 1 / 2^33 + 1 / 2^86
  | 2 => 1 / 2^38 + 1 / 2^86
  | _ => 1 / 2^44 + 1 / 2^86
def offers : ℕ → ℕ | 0 => 722181 | 1 => 898520 | 2 => 1090041 | _ => 1328199
def carries : ℕ → ℕ | 0 => 53125 | 1 => 55563 | 2 => 55713 | _ => 55304

def chance (n : ℕ) : ℚ := ((hits * n : ℕ) : ℚ) / 2^144
def reject (nx ns : ℕ) : ℚ := ((nx - ns : ℕ) : ℚ) / nx
def denominator (p : ℚ) := 1 - z * (1 - p)

/-- Numerators on the 10^10 scale used for newSR. -/
def sr : ℕ → ℕ
  | 0 => 11867760575
  | 1 => 11974504509
  | 2 => 11976707271
  | _ => 11963683173

/-- Upper bounds in ten-thousandths of the stage allowance. -/
def share : ℕ → ℕ | 0 => 6578 | 1 => 8241 | 2 => 8614 | _ => 6735

def Gates (l nx ns : ℕ) : Prop :=
  let p := chance ns
  0 < ns ∧ ns ≤ nx ∧ hits * nx * carries l < 2^144 ∧
  0 < denominator p ∧
  ((sr l - 1 : ℕ) / 10^10 : ℚ) * denominator p < z * p ∧
  z * p ≤ (sr l / 10^10) * denominator p

instance (l nx ns : ℕ) : Decidable (Gates l nx ns) := by unfold Gates; infer_instance

set_option maxHeartbeats 3000000 in
theorem gates_eval : ∀ l < 4, Gates l (examined l) (accepted l) := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
theorem upper_eval : ∀ l < 4,
    let miss := 1 - chance (accepted l)
    0 ≤ miss ∧ offers l < 2^21 ∧ share l ≤ 10000 ∧
    loss l + powUpper miss 21 (offers l) + reject (examined l) (accepted l) ^ 14 ≤
      (share l / 10000 : ℚ) / 2 ^ bits l := by decide +kernel

theorem gates {l : ℕ} (hl : l < 4) :
    Gates l (layer l).words.card (layer l).selected.card := by
  rw [(counts hl).1, (counts hl).2.2]
  exact gates_eval l hl

/-- The multiplier x * t / y in Alias29PortGeo.MoU_le for any rate up to ZR.
The same rounded numerator works throughout the interval. -/
theorem offer_multiplier {l : ℕ} (hl : l < 4) {t : ℝ} (ht : t ≤ (z : ℝ)) :
    let x := (chance (layer l).selected.card : ℝ)
    let y := 1 - (1 - x) * t
    0 ≤ x ∧ x ≤ 1 ∧ 0 < y ∧ x * t / y ≤ (sr l : ℝ) / 10^10 := by
  rw [(counts hl).2.2]
  obtain ⟨_, _, _, pos, _, cap⟩ := gates_eval l hl
  have hc : 0 ≤ chance (accepted l) := by
    unfold chance
    exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)
  have h0 := (Rat.cast_le (K := ℝ)).mpr hc
  have h1 := (Rat.cast_le (K := ℝ)).mpr (sub_nonneg.mp (upper_eval l hl).1)
  have hpos := (Rat.cast_lt (K := ℝ)).mpr pos
  have hcap := (Rat.cast_le (K := ℝ)).mpr cap
  unfold denominator at hpos hcap
  push_cast at h0 h1 hpos hcap
  have hy := sub_le_sub_left (mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr h1)) (1 : ℝ)
  rw [mul_comm t] at hy
  have yp := lt_of_lt_of_le hpos hy
  refine ⟨h0, h1, yp, (div_le_iff₀ yp).mpr ?_⟩
  rw [mul_comm _ t]
  exact (mul_le_mul_of_nonneg_right ht h0).trans
    (hcap.trans (mul_le_mul_of_nonneg_left hy
      (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _))))

def stageCost (l nx ns : ℕ) : ℚ :=
  loss l + (1 - chance ns) ^ offers l + reject nx ns ^ 14

theorem stage_share {l : ℕ} (hl : l < 4) :
    stageCost l (layer l).words.card (layer l).selected.card ≤
      (share l / 10000 : ℚ) / 2 ^ bits l := by
  obtain ⟨hx, hn, _, hb⟩ := upper_eval l hl
  rw [(counts hl).1, (counts hl).2.2]
  exact le_trans (add_le_add_left (add_le_add_right (pow_le_upper _ hx _ _ hn) _) _) hb

/-- Same real-valued stage bound as in Uniform2753Bridge, with the small
additional allowance for rejections omitted from the right hand side. -/
theorem stage {l : ℕ} (hl : l < 4) :
    (loss l : ℝ) + (1 - (chance (layer l).selected.card : ℝ)) ^ offers l +
      (reject (layer l).words.card (layer l).selected.card : ℝ) ^ 14 ≤ 1 / 2 ^ bits l := by
  have h : (share l / 10000 : ℚ) ≤ 1 := by
    rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 10000), one_mul]
    exact_mod_cast (upper_eval l hl).2.2.1
  have b := (stage_share hl).trans (div_le_div_of_nonneg_right h (pow_nonneg (by norm_num) _))
  have e := (Rat.cast_le (K := ℝ)).mpr b
  unfold stageCost at e
  push_cast at e
  exact e

#print axioms pow_le_upper
#print axioms gates
#print axioms offer_multiplier
#print axioms stage_share
#print axioms stage
end Rates
end Uniform2753.CountScreen
