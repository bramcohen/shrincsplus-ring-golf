import Uniform2754LightWidthFactors
import Uniform2752LightWidthWeight

/-! UNTESTED. Bridge from the Init-only closed form of `LightWidthFactors` to `BankLoad.widthWeight`.
`widthScale_fixed` evaluates `widthScale i` as the quotient `widthNum i / widthDen` by kernel evaluation, and
`widthWeight_fixed` shows the reduced pair of `widthWeight i` is `widthPair i`, through the gcd reduction
(`Nat.coprime_div_gcd_div_gcd`) and `Rat.num_div_eq_of_coprime`. No `sorry`. -/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000
namespace BankLoad

open _root_.Uniform2754.LightWidthFactors (widthNum widthDen widthGcd widthPair widthDen_pos)

theorem widthScale_fixed (i : Fin 3) : widthScale i = (widthNum i.val : ℚ) / (widthDen : ℚ) := by
  fin_cases i <;> decide +kernel

theorem widthWeight_fixed (i : Fin 3) : widthWeight i = widthPair i.val := by
  have hd : 0 < widthDen := widthDen_pos
  have gpos : 0 < widthGcd i.val := Nat.gcd_pos_of_pos_right _ hd
  have cop : Nat.Coprime (widthNum i.val / widthGcd i.val) (widthDen / widthGcd i.val) :=
    Nat.coprime_div_gcd_div_gcd gpos
  have bpos : 0 < widthDen / widthGcd i.val := Nat.div_pos (Nat.gcd_le_right _ hd) gpos
  have hN : (widthNum i.val / widthGcd i.val) * widthGcd i.val = widthNum i.val :=
    Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hD : (widthDen / widthGcd i.val) * widthGcd i.val = widthDen :=
    Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have eq : widthScale i =
      (((widthNum i.val / widthGcd i.val : ℕ) : ℤ) : ℚ) /
        (((widthDen / widthGcd i.val : ℕ) : ℤ) : ℚ) := by
    rw [widthScale_fixed]
    have g0 : (widthGcd i.val : ℚ) ≠ 0 := by exact_mod_cast gpos.ne'
    have b0 : ((widthDen / widthGcd i.val : ℕ) : ℚ) ≠ 0 := by exact_mod_cast bpos.ne'
    have d0 : (widthDen : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    have h1 : (widthNum i.val : ℚ) =
        ((widthNum i.val / widthGcd i.val : ℕ) : ℚ) * widthGcd i.val := by exact_mod_cast hN.symm
    have h2 : (widthDen : ℚ) = ((widthDen / widthGcd i.val : ℕ) : ℚ) * widthGcd i.val := by
      exact_mod_cast hD.symm
    simp only [Int.cast_natCast]
    rw [div_eq_div_iff d0 b0]
    rw [h1, h2]
    ring
  have hn := Rat.num_div_eq_of_coprime
    (a := ((widthNum i.val / widthGcd i.val : ℕ) : ℤ))
    (b := ((widthDen / widthGcd i.val : ℕ) : ℤ)) (by exact_mod_cast bpos)
    (by simpa [Int.natAbs_natCast] using cop)
  have hdn := Rat.den_div_eq_of_coprime
    (a := ((widthNum i.val / widthGcd i.val : ℕ) : ℤ))
    (b := ((widthDen / widthGcd i.val : ℕ) : ℤ)) (by exact_mod_cast bpos)
    (by simpa [Int.natAbs_natCast] using cop)
  unfold widthWeight widthPair
  rw [eq]
  refine Prod.ext ?_ ?_
  · show ((((widthNum i.val / widthGcd i.val : ℕ) : ℤ) : ℚ) /
      (((widthDen / widthGcd i.val : ℕ) : ℤ) : ℚ)).num.toNat = _
    rw [hn]
    simp
  · show ((((widthNum i.val / widthGcd i.val : ℕ) : ℤ) : ℚ) /
      (((widthDen / widthGcd i.val : ℕ) : ℤ) : ℚ)).den = _
    exact_mod_cast hdn

#print axioms widthScale_fixed
#print axioms widthWeight_fixed
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
