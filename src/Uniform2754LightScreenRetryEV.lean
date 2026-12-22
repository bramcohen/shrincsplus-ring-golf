import Uniform2754LightScreenIdentify
import Uniform2754LightScreenTakeEV

/-! UNTESTED. Transporting a subtraction with an admissible retry.

`assess` compares at `takeEV g dec won - takeEV g dec retry`. If the retry average is at most an admissible retry plus a gap plus an exceptional term, in `ℝ≥0∞`, then the winnings minus the admissible
retry minus the gap minus the exceptional term is at most the real difference (`sub_charges_le`, truncated subtraction `tsub_tsub` and antitonicity of `tsub` in the subtrahend). Hence any amount below
the left side is an amount below `won - retry` (`amount_of_charges`), the form `hy` of `comparison_of_identified`. The won average can be the exact refreshed stake of
`refreshed_stake_eq_takeEV`; no equality beyond that is assumed. -/
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open scoped ENNReal
noncomputable section

/-- UNTESTED. Subtracting a larger retry bound and the charges one by one is below subtracting the real retry. -/
theorem sub_charges_le (W R R' gap exc : ℝ≥0∞) (h : R ≤ R' + gap + exc) :
    W - R' - gap - exc ≤ W - R := by
  rw [tsub_tsub, tsub_tsub]
  exact tsub_le_tsub_left (by rw [add_assoc] at h; exact h) W

/-- UNTESTED. An amount below the winnings net of admissible retry and charges is an amount below winnings net of retry. -/
theorem amount_of_charges (W R R' gap exc y : ℝ≥0∞) (h : R ≤ R' + gap + exc)
    (hy : y ≤ W - R' - gap - exc) : y ≤ W - R :=
  hy.trans (sub_charges_le W R R' gap exc h)

#print axioms sub_charges_le
#print axioms amount_of_charges
end
end Short2755.Primary.RootGame.Alias29.External.Projection
