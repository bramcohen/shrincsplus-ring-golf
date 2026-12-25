import Uniform2752LightNumericRows
import Uniform2754LightChargeCross

/-! UNTESTED. Normalize the width-dependent fraction once. Multiplication by each load entry only changes its numerator. -/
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


def widthScale (i : Fin 3) : ℚ :=
  (_root_.Short2755.npos i.val : ℚ) * Load.unitCap i * 10^6 / 2^200

def widthWeight (i : Fin 3) : ℕ × ℕ :=
  ((widthScale i).num.toNat, (widthScale i).den)

def pooledWeight (t : Fin 28) (i : Fin 3) : ℕ × ℕ :=
  ((widthWeight i).1 * Load.pooled i.val (t.val+1), (widthWeight i).2)

theorem widthWeight_eq (i : Fin 3) :
    ((widthWeight i).1 : ℚ) / (widthWeight i).2 = widthScale i := by
  have nn : 0 ≤ widthScale i := by
    have h := Load.capPos i
    unfold widthScale
    positivity
  have cast : ((widthScale i).num.toNat : ℚ) = ((widthScale i).num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr nn)
  change ((widthScale i).num.toNat : ℚ) / (widthScale i).den = _
  rw [cast, Rat.num_div_den]

theorem pooledWeight_cross (t : Fin 28) (i : Fin 3) :
    (pooledWeight t i).1 * (billWeight t i.val).2 =
      (billWeight t i.val).1 * (pooledWeight t i).2 := by
  have left : 0 < (pooledWeight t i).2 := (widthScale i).den_pos
  have right : 0 < (billWeight t i.val).2 := by
    rw [billWeight, dif_pos i.isLt]
    exact (Load.commonPrice i t * Load.unitCap i * 10^6).den_pos
  have eq : ((pooledWeight t i).1 : ℚ) / (pooledWeight t i).2 =
      ((billWeight t i.val).1 : ℚ) / (billWeight t i.val).2 := by
    rw [← billWeight_eq]
    simp only [pooledWeight, Nat.cast_mul, Load.commonPrice, Load.common]
    rw [mul_comm ((widthWeight i).1 : ℚ), mul_div_assoc, widthWeight_eq, widthScale]
    ring
  have ld : ((pooledWeight t i).2 : ℚ) ≠ 0 := by exact_mod_cast left.ne'
  have rd : ((billWeight t i.val).2 : ℚ) ≠ 0 := by exact_mod_cast right.ne'
  have cross := (div_eq_div_iff ld rd).mp eq
  exact_mod_cast cross

#print axioms pooledWeight_cross
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
