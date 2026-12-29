import Uniform2752InteriorBandOwnerFiber
import Uniform2752InteriorBandSiteBill

/-! The basic rate bounds both a released label of cost one
and the fresh off-center residue count in units of 1/2048. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Labels.Fresh
open Uniform2752InteriorBandRates
set_option autoImplicit false

theorem basic_max {u q s : ℕ} (hu : 2 ≤ u) (live : 1024 < u * 2^s) :
    value (basic u q s) = max (q : ℚ)
      ((q : ℚ) * 2048 * hits u (2^s) / (((u-1)*2^s : ℕ) : ℚ)) := by
  have d : 0 < (u-1)*2^s := Nat.mul_pos (by omega) (by positivity)
  have pd : (0:ℚ) < (((u-1)*2^s : ℕ) : ℚ) := by exact_mod_cast d
  unfold basic
  dsimp only
  rw [if_neg (not_le.mpr live)]
  change value (if q * ((u-1)*2^s) ≥ q * 2048 * hits u (2^s) then (q,1)
    else (q*2048*hits u (2^s),(u-1)*2^s)) = _
  split
  · rename_i ge
    rw [max_eq_left ((div_le_iff₀ pd).mpr (by exact_mod_cast ge))]
    simp [value]
  rename_i lt
  rw [max_eq_right ((le_div_iff₀ pd).mpr (by exact_mod_cast (le_of_not_ge lt)))]
  simp [value]

theorem fresh_cap {u q s : ℕ} (hu : 2 ≤ u) (hq : 0 < q) (live : 1024 < u * 2^s)
    {w z : ℕ} (hw : w < u) (hz : z < 2049) :
    max 1 (2048 * ((ownerPairs u w (2^s) z).card : ℚ) /
      (((u-1)*2^s : ℕ) : ℚ)) ≤ value (basic u q s) / q := by
  rw [basic_max hu live,le_div_iff₀ (by positivity),max_mul_of_nonneg _ _ (by positivity),
    one_mul]
  refine max_le_max le_rfl ?_
  rw [div_mul_eq_mul_div,mul_comm _ (q:ℚ),← mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (owner_count hw hz _)) (by positivity)) (by positivity)

#print axioms fresh_cap
end Short2755.Primary.RootGame.Alias29.Contacts.Labels.Fresh
