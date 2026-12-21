import Uniform2754T2Sources
/-!
UNTESTED (not built by the author).

`0 < feeDen q`: the common denominator is a product of positive factors (`2^500`, a power of `1024 * precision`, the
denominator at zero, a power of 2048).  The same two positivity facts are used where `common` is first stated.
No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open MenuDP
open Bands.Cohorts.ChainRim.Adjusted.Tight

namespace Sources

theorem feeDen_pos (q : ℕ) : 0 < feeDen q := by
  have hd : 0 < denominator 0 := by unfold denominator; positivity
  have hp : 0 < precision := by unfold precision; positivity
  unfold feeDen PhysicalSum.ChainRim.Duty.LatePair.Joint.common
  positivity

#print axioms feeDen_pos
end Sources
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
