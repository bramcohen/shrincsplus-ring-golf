import RetainFourthJoin62752
import RetainThirdJoinProof62752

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

theorem checked3_eq : Represents s6 4 checked3 := by
  intro F
  rw [stage3 F, RetainPacked2752.sevenBands band3 F (append3 F),
    targets3_0_eq, targets3_1_eq, targets3_2_eq, targets3_3_eq, targets3_4_eq, targets3_5_eq, targets3_6_eq]
  simp only [checked3, append_eq, Nat.add_assoc]

theorem stage4 : Represents s6 5 (band4 0 6) := by
  have next := condensedStage s6 4 checked3 inputs4 fresh4 checked3_eq
    (by decide) (by decide) (by decide) (by decide) encoded4 fresh4_eq
  intro F
  rw [whole4, RetainBatch2752.radix_eq]
  exact next F

theorem append4 (F : RetainPacked2752.Output → ℕ) (lo mid hi : ℕ)
    (l : lo ≤ mid) (h : mid ≤ hi) :
    RetainBatch2752.value F (band4 lo hi) = RetainBatch2752.value F (band4 lo mid) + RetainBatch2752.value F (band4 (mid+1) hi) := by
  unfold band4
  rw [join_slice F 16 4 6 (by decide) (by decide) lo mid hi l h, append_eq]

end Sweep
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
