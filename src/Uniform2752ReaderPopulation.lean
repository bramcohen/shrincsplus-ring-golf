import Uniform2752ReaderGridTop

/-! Convert the source pricing inequality on the paired-key population.
Every active exterior pays four launch fees and every inactive exterior
pays one. The suffix amount is defined on the whole grid with its
inactive values already zeroed by the caller. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows Finset
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000

variable {Ω : Type} [Fintype Ω] [Nonempty Ω] (Us : Ω → Prop)

/-- The extra term is 1 off the usable population and 4f on it. -/
def addLaunch (y : PairValues Ω) : PairValues Ω := fun ω a b =>
  (if Us ω then 4*floorQ else 1) + y ω a b

private theorem charge_average {n m e r t : ℚ} (hm : 0 < m) (hn : 0 < n) :
    ((m*r + e*m*(1-r))*n + t) / (m*n) =
      e + t/(m*n) + r*(1-e) := by
  have pos := mul_pos hm hn
  apply (div_eq_iff pos.ne').mpr
  conv_rhs => rw [add_mul, add_mul, div_mul_cancel₀ _ pos.ne']
  ring

theorem grid_launch (y : PairValues Ω) (ε : ℚ)
    (hε : (Fintype.card {ω // ¬ Us ω} : ℚ) = ε * Fintype.card Ω) :
    gridMean (addLaunch Us y) = ε + gridMean y + credit ε := by
  let r := 4 * floorQ
  have a : (∑ ω, if Us ω then r else 1) =
      (Fintype.card Ω : ℚ)*r + ε * Fintype.card Ω * (1-r) := by
    have split (ω : Ω) :
        (if Us ω then r else 1) = r + if ¬ Us ω then 1-r else 0 := by
      by_cases h : Us ω <;> simp [h]
    simp only [split, sum_add_distrib, ← sum_filter, sum_const, card_univ, nsmul_eq_mul]
    rw [← hε, Fintype.card_subtype]
  have launch : (∑ ω, ∑ _a : Fin (2^128), ∑ _s : Fin (2^128),
      if Us ω then r else 1) =
      ((Fintype.card Ω : ℚ)*r + ε * Fintype.card Ω * (1-r)) * (2^128 * 2^128) := by
    rw [← a, sum_mul]
    refine sum_congr rfl fun ω _ => ?_
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  have hm : (0:ℚ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  unfold gridMean addLaunch credit
  simp only [sum_add_distrib]
  rw [launch]
  exact charge_average hm (by positivity)

theorem launch_source (y : PairValues Ω) (ε : ℚ)
    (hε : (Fintype.card {ω // ¬ Us ω} : ℚ) = ε * Fintype.card Ω)
    (lo : 0 ≤ ε) (hi : ε ≤ 1/2^160) (nn : ∀ ω a b, 0 ≤ y ω a b) :
    castQ ε + castQ (gridMean y) + castQ (credit ε) =
      castQ (gridMean (addLaunch Us y)) := by
  have hy : 0 ≤ gridMean y :=
    div_nonneg (sum_nonneg fun ω _ => sum_nonneg fun a _ => sum_nonneg fun b _ => nn ω a b)
      (by positivity)
  have hc : 0 ≤ credit ε :=
    mul_nonneg (by decide +kernel : (0:ℚ) ≤ 4*floorQ)
      (sub_nonneg.mpr (hi.trans (by decide +kernel)))
  rw [grid_launch Us y ε hε]
  unfold castQ
  rw [← ENNReal.ofReal_add (Rat.cast_nonneg.mpr lo) (Rat.cast_nonneg.mpr hy),
    ← Rat.cast_add, ← ENNReal.ofReal_add (Rat.cast_nonneg.mpr (add_nonneg lo hy))
      (Rat.cast_nonneg.mpr hc), ← Rat.cast_add]

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
