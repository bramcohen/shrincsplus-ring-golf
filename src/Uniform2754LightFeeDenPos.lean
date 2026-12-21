import Uniform2754T2Sources
/-!
UNTESTED (not built by the author).

`0 < feeDen q`: the common denominator is a product of positive factors (`2^500`, a power of `1024 * precision`, the
denominator at zero, a power of 2048).  The two atoms are closed by `positivity` or by kernel evaluation, so no
definition has to be named.  No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open scoped Classical

namespace Sources

theorem feeDen_pos (q : ℕ) : 0 < feeDen q := by
  unfold feeDen PhysicalSum.ChainRim.Duty.LatePair.Joint.common
  refine Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by positivity) (Nat.pow_pos ?_)) ?_) (by positivity)
  all_goals first | positivity | decide +kernel

#print axioms feeDen_pos
end Sources
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
