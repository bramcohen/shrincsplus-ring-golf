import RetainSecondJoin62752
import RetainColumnBandsProof2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint (gridUnit)
open Paired.Duty.Numeric Paired.RapidRank
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Forward RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 65536

namespace Sweep
open RetainBatch2752 (value append_eq expand_eq)
open RetainPacked2752.Check6

theorem stage2 : Represents s6 3 (band2 0 6) := by
  have first : Represents s6 2 checked := checked_eq
  have next := staged s6 2 checked secondInputs fresh2 first
    (by decide) (by decide) (by decide) (by decide) secondInputs_eq secondRest_eq fresh2_eq
  intro F
  rw [whole2, RetainBatch2752.radix_eq]
  exact next F

theorem append2 (F : RetainPacked2752.Output → ℕ) (lo mid hi : ℕ)
    (l : lo ≤ mid) (h : mid ≤ hi) :
    RetainBatch2752.value F (band2 lo hi) = RetainBatch2752.value F (band2 lo mid) + RetainBatch2752.value F (band2 (mid+1) hi) := by
  unfold band2
  rw [join_slice F 16 2 6 (by decide) (by decide) lo mid hi l h, append_eq]

end Sweep
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
