import RetainThirdJoin62752
import RetainCondenseProof2752
import RetainSecondJoinProof62752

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

theorem checked2_eq : Represents s6 3 checked2 := by
  intro F
  rw [stage2 F, RetainPacked2752.sevenBands band2 F (append2 F),
    targets0_eq, targets1_eq, targets2_eq, targets3_eq, targets4_eq, targets5_eq, targets6_eq]
  simp only [checked2, append_eq, Nat.add_assoc]

theorem stage3 : Represents s6 4 (band3 0 6) := by
  have next := condensedStage s6 3 checked2 inputs3 fresh3 checked2_eq
    (by decide) (by decide) (by decide) (by decide) encoded3 fresh3_eq
  intro F
  rw [whole3, RetainBatch2752.radix_eq]
  exact next F

theorem append3 (F : RetainPacked2752.Output → ℕ) (lo mid hi : ℕ)
    (l : lo ≤ mid) (h : mid ≤ hi) :
    RetainBatch2752.value F (band3 lo hi) = RetainBatch2752.value F (band3 lo mid) + RetainBatch2752.value F (band3 (mid+1) hi) := by
  unfold band3
  rw [join_slice F 16 3 6 (by decide) (by decide) lo mid hi l h, append_eq]

end Sweep
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
