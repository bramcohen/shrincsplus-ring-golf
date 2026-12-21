import Uniform2754LightFeeDenPos
/-!
UNTESTED (not built by the author).

`0 < vDen gridUnit q w E L`: a product of positive powers, the grid unit `1000000 * 2^320` and `feeDen q`
(`feeDen_pos`).  This is the positivity of every row denominator needed by `LightTariffPrice.common_scale`.
No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open scoped Classical

namespace Sources

theorem vDen_pos (q : ℕ) (w : Window) (E L : ℕ) : 0 < vDen gridUnit q w E L := by
  unfold vDen
  have h := feeDen_pos q
  have g : 0 < gridUnit := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (by decide))
    (Nat.pow_pos (by decide))) g) h

#print axioms vDen_pos
end Sources
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
