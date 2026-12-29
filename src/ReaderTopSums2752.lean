import Uniform2752ReaderTop

/-! ReaderTop2752 §§2 and 5. Normalize the path and source triple
sums against one common charge and absorb the retained-win overhead. -/
namespace Uniform2752.Machine
open Short2755.Windows (biasFactor floorQ)
open ShrincsGolf (FAILURE)
open Finset
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
  (castQ credit top_of_path)
open scoped Classical ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 2000
variable {Ω : Type} [Fintype Ω] [Nonempty Ω]

theorem reader_pay_sum (Us : Ω → Prop) (c ε : ℚ)
    (count : (Fintype.card {ω // ¬ Us ω} : ℚ) = ε * Fintype.card Ω)
    (fee : Ω → Fin (2^128) → Fin (2^128) → ℚ) :
    (∑ ω, ∑ a, ∑ b, (fee ω a b + if ¬ Us ω then 1 else c)) /
        ((Fintype.card Ω : ℚ) * (2^128 * 2^128)) =
      ε + (∑ ω, ∑ a, ∑ b, fee ω a b) / ((Fintype.card Ω : ℚ) * (2^128 * 2^128)) +
        c * (1 - ε) := by
  have const : (∑ ω, if ¬ Us ω then 1 else c) =
      (ε + c * (1 - ε)) * Fintype.card Ω := by
    have ind : (∑ ω, if ¬ Us ω then (1 : ℚ) else 0) = ε * Fintype.card Ω := by
      rw [← count, Fintype.card_subtype, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have step (ω : Ω) : (if ¬ Us ω then 1 else c) =
        (if ¬ Us ω then (1 : ℚ) else 0) * (1 - c) + c := by split <;> ring
    simp only [step, sum_add_distrib, ← sum_mul, ind, sum_const, card_univ, nsmul_eq_mul]
    ring
  have pad : (∑ ω, ∑ _a : Fin (2^128), ∑ _b : Fin (2^128), if ¬ Us ω then 1 else c) =
      (ε + c * (1 - ε)) * ((Fintype.card Ω : ℚ) * (2^128 * 2^128)) := by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat, ← mul_sum, const]
    ring
  have pos : (Fintype.card Ω : ℚ) * (2^128 * 2^128) ≠ 0 := by positivity
  simp only [sum_add_distrib, pad, add_div, mul_div_cancel_right₀ _ pos]
  ring
#print axioms reader_pay_sum

/-- Normalize the sum from installedPath2752 with the same common charge
as reader_top_sums. Here d is launchDelta ε. -/
theorem reader_path_allowance (Us : Ω → Prop) (ε d : ℚ) (N : ℕ)
    (count : (Fintype.card {ω // ¬ Us ω} : ℚ) = ε * Fintype.card Ω)
    (X fee : Ω → Fin (2^128) → Fin (2^128) → ℚ)
    (path : (∑ ω, ∑ a, ∑ b, X ω a b) ≤
      (Fintype.card {ω // ¬ Us ω} : ℚ) * (2^128 * 2^128) +
        (∑ ω, ∑ a, ∑ b, fee ω a b) +
        ((Fintype.card Ω : ℚ) * (2^128 * 2^128)) * d +
        ((Fintype.card Ω : ℚ) * (2^128 * 2^128)) * (6 * N * floorQ^2)) :
    ENNReal.ofReal (((∑ ω, ∑ a, ∑ b, X ω a b) /
        ((Fintype.card Ω : ℚ) * (2^128 * 2^128)) : ℚ) : ℝ) ≤
      ENNReal.ofReal ((ε + (∑ ω, ∑ a, ∑ b, fee ω a b) /
        ((Fintype.card Ω : ℚ) * (2^128 * 2^128)) : ℚ) : ℝ) +
      ENNReal.ofReal ((d + 6 * N * floorQ^2 : ℚ) : ℝ) := by
  refine le_trans ?_ ENNReal.ofReal_add_le
  rw [← Rat.cast_add]
  apply ENNReal.ofReal_le_ofReal
  apply Rat.cast_le.mpr
  rw [count, mul_assoc ε] at path
  have pos : 0 < (Fintype.card Ω : ℚ) * (2^128 * 2^128) := by positivity
  refine (div_le_div_of_nonneg_right path pos.le).trans_eq ?_
  rw [add_div, add_div, add_div, mul_div_cancel_right₀ _ pos.ne',
    mul_div_cancel_left₀ _ pos.ne', mul_div_cancel_left₀ _ pos.ne', add_assoc]

#print axioms reader_path_allowance

/-- Combine installedWin2752, installedPath2752 and reindexed_source_price.
Take fee to be the suffix price plus the signal indicator, zero off Us. -/
theorem reader_top_sums (Us : Ω → Prop) (ε : ℚ) (N : ℕ)
    (hn : N ≤ 2^127) (h0 : 0 ≤ ε) (he : ε ≤ 1 / 2^160)
    (count : (Fintype.card {ω // ¬ Us ω} : ℚ) = ε * Fintype.card Ω)
    (X fee : Ω → Fin (2^128) → Fin (2^128) → ℚ) (nn : ∀ ω a b, 0 ≤ fee ω a b)
    (win bill : ENNReal)
    (transfer : win ≤ FAILURE + ENNReal.ofReal (biasFactor : ℝ) *
      ENNReal.ofReal (((∑ ω, ∑ a, ∑ b, X ω a b) /
        ((Fintype.card Ω : ℚ) * (2^128 * 2^128)) : ℚ) : ℝ))
    (path : (∑ ω, ∑ a, ∑ b, X ω a b) ≤
      (Fintype.card {ω // ¬ Us ω} : ℚ) * (2^128 * 2^128) +
        (∑ ω, ∑ a, ∑ b, fee ω a b) +
        ((Fintype.card Ω : ℚ) * (2^128 * 2^128)) *
          (1 / 2^1500 + 3115008 * 2^40 * floorQ * ε) +
        ((Fintype.card Ω : ℚ) * (2^128 * 2^128)) * (6 * N * floorQ^2))
    (source : ENNReal.ofReal (((∑ ω, ∑ a, ∑ b,
        (fee ω a b + if ¬ Us ω then 1 else 4 * floorQ)) /
        ((Fintype.card Ω : ℚ) * (2^128 * 2^128)) : ℚ) : ℝ) ≤ bill) :
    win ≤ ENNReal.ofReal (biasFactor : ℝ) * bill := by
  have hf : FAILURE = ENNReal.ofReal (floorQ : ℝ) := by
    unfold FAILURE floorQ
    push_cast
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  rw [hf] at transfer
  refine top_of_path hn h0 he transfer
    (reader_path_allowance Us ε _ N count X fee path) ?_
  have common : 0 ≤ ε + (∑ ω, ∑ a, ∑ b, fee ω a b) /
      ((Fintype.card Ω : ℚ) * (2^128 * 2^128)) :=
    add_nonneg h0 (div_nonneg (sum_nonneg fun ω _ => sum_nonneg fun a _ =>
      sum_nonneg fun b _ => nn ω a b) (by positivity))
  have hc : 0 ≤ 4 * floorQ * (1 - ε) :=
    mul_nonneg (by norm_num [floorQ]) (sub_nonneg.mpr (he.trans (by norm_num)))
  unfold castQ credit
  rw [← ENNReal.ofReal_add (Rat.cast_nonneg.mpr common) (Rat.cast_nonneg.mpr hc),
    ← Rat.cast_add, ← reader_pay_sum Us (4 * floorQ) ε count fee]
  exact source

#print axioms reader_top_sums
end Uniform2752.Machine
