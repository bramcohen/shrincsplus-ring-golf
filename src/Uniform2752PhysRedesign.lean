import Uniform2752PhysSheet
import Uniform2752StrictSheet

/-!
The physical-order sheet at the redesign caps of `docs/reduction/FSOwnerRedesign2752.md`
(owner offers 1150000, HT0 limits 1100000/11800/2540, exact failure log). The rows, layer offers,
rates, weights and `zr` are those of `strict2752`. The new data are:

* `own = (1250000, 5, 637, 1871, 1266159932314)`: `r^1250000`, the owner phase above the width row
  (OwnerRun work at most 1289336 ≤ 1250000 + row 1..3 slack, §"Calling limits").
* `ht0 = (1870411, 7, 6558, 6617, 1987677325729)`: `r^1870411`, the HT0 hard factor (1862763 ≤ 1870411).
* `B = 2^−19, 2^−23`: the old-shortage allowances at owner and HT0.
* `F = 1.4642·10^−9, 2.7628·10^−9`: upward roundings of the checker's failure rates
  `1.46414818…·10^−9` and `2.76277557…·10^−9`.
* `U`: the 27 levels, upward millionth roundings of the self-loop solution.

`physRedesign_check` holds by `decide +kernel`. The moment `z₀·zr·U₀` is below `65505.502`, and
`physRedesign_remaining` gives `R^3349798` for a run whose frames meet `Phys.Law`.
-/
set_option autoImplicit false
set_option Elab.async false

namespace Uniform2752.PhysRedesign
open Uniform2752.PhysSheet (Phys)
open Uniform2752.Service.TariffRerun.Strict2752 (strict2752 first_row)
open Uniform2754.Calls (R)
open Uniform2754.Calls.Retry (Frame run)
open Finset BigOperators
noncomputable section

/-- **The redesign's physical sheet.** -/
def physRedesign : Phys where
  S := strict2752
  own := (1250000, 5, 637, 1871, 1266159932314)
  ht0 := (1870411, 7, 6558, 6617, 1987677325729)
  B i := if i = 0 then 1/2^19 else 1/2^23
  F i := if i = 0 then 14642/10^13 else 27628/10^13
  U := [20323947001, 25301965546, 30318814126, 35374948983, 40470833539, 45606938535,
    50783742177, 56001730286, 61261396445, 66563242161, 71907777021, 77295518858, 82726993916,
    88202737022, 93723291763, 99289210666, 104901055380, 110559396869, 116264815604,
    122017901761, 127819255427, 133669486800, 139569215574, 145518967749, 151506825691,
    156091377106, 1000000]

/-- **The redesign sheet passes the check.** -/
theorem physRedesign_check : physRedesign.check = true := by decide +kernel

theorem physRedesign_valid : physRedesign.Valid := Phys.check_sound _ physRedesign_check

/-- The moment, against the note's `65505.499`. -/
theorem physRedesign_moment :
    physRedesign.S.z 0 * physRedesign.S.zr * physRedesign.Uq 0 ≤ 65505502 / 1000 := by
  decide +kernel

/-- **The redesign run leaves `R^3349798`** for frames meeting the physical law. -/
theorem physRedesign_remaining {H Ω : Type} [Fintype Ω] (draw : ℕ → ℕ → H → Ω → Frame H)
    (law : ∀ n j h, j < 26 → physRedesign.Law (draw n j h) j) (n : ℕ) (h : H) :
    R * run draw n 0 h ≤ R ^ (3349798:ℕ) := by
  have g := Phys.remaining physRedesign_valid draw law n h
  rwa [show Alt131.BUDGET_SIGN - (physRedesign.S.ws.getD 0 (0,0,0,1,0)).1 = 3349798 from
    first_row] at g

end
end Uniform2752.PhysRedesign
