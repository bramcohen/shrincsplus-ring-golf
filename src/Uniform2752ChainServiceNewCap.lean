import Alias29SearchRates
import Alias29Powers
import Alias29PortCostSound
set_option autoImplicit false

/-! 2,752 port of `Uniform2754ChainServiceNewCap`, parametric.

Main already has the generic form of `hardCap`: `Alias29.SearchCost.fee_power`
(`0 < B -> 16*n <= B*d -> rate B ^ n <= 2^d`, in `Alias29SearchRates`).  `hardCap_of` is its use at `d = 7`
(`2^7 = 128 <= 160`).  `baseCap` has no signature numeral (only `S`) and is unchanged.

Parameters left: the hard-cap exponent `n` of the 2,752 layer-0 charge (2,753 value: `1506183`), as the hypothesis
`16 * n <= 7 * BUDGET_SIGN`; `BUDGET_SIGN = 3744996` is the same on main for the 2,752 profile
(`ShrincsGolf.Parameters`).  Check at the 2,753 value: `16 * 1506183 = 24098928 <= 26214972 = 7 * 3744996`.
NOT compiled (no toolchain). -/
namespace Uniform2752.Service.Fee.Ordinary
open Alias29.Signing Alias29.SearchCost
noncomputable section

theorem hardCap_of {n : ℕ} (hn : 16 * n ≤ 3744996 * 7) : rate 3744996 ^ n ≤ 160 :=
  (fee_power (B := 3744996) (n := n) (d := 7) (by norm_num) hn).trans (by norm_num)

/-- The 2,753 exponent, kept as the regression instance; the 2,752 exponent goes through `hardCap_of`. -/
theorem hardCap_1506183 : rate 3744996 ^ (1506183 : ℕ) ≤ 160 :=
  hardCap_of (n := 1506183) (by norm_num)

theorem baseCap {n : ℕ} (h : n ≤ 2 * S) : (n : ℝ) / S ≤ 160 := by
  rw [div_le_iff₀ S_pos]
  have b : n ≤ 160 * S := h.trans (Nat.mul_le_mul_right S (by decide))
  exact_mod_cast b

#print axioms hardCap_of
#print axioms hardCap_1506183
#print axioms baseCap
end
end Uniform2752.Service.Fee.Ordinary
