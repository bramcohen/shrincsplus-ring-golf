import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- The coefficient of one older choice. The first m of the g bonuses are marked. -/
def picks (N g m r : ℕ) : ℕ :=
  let y := min N g
  let z := min y m
  ∑ x ∈ range (z+1), ∑ w ∈ range (y-z+1),
    if x+w ≤ r then z.choose x * 4^x * (y-z).choose w * 2^w * (N-y).choose (r-(x+w))
    else 0

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
