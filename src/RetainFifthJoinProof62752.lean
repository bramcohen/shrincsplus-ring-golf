import RetainColumnPartsProof2752
import RetainFifthJoin62752
import RetainFourthJoinProof62752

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

theorem checked4_eq : Represents s6 5 checked4 := by
  intro F
  have e2 : RetainBatch2752.value F (band4 2 2) = RetainBatch2752.value F targets4_2 := by
    rw [band4, join_parts F 16 4 6 (by decide) (by decide) 2 full4, parts4_2]
  have e3 : RetainBatch2752.value F (band4 3 3) = RetainBatch2752.value F targets4_3 := by
    rw [band4, join_parts F 16 4 6 (by decide) (by decide) 3 full4, parts4_3]
  have e4 : RetainBatch2752.value F (band4 4 4) = RetainBatch2752.value F targets4_4 := by
    rw [band4, join_parts F 16 4 6 (by decide) (by decide) 4 full4, parts4_4]
  rw [stage4 F, RetainPacked2752.sevenBands band4 F (append4 F)]
  simp only [checked4, append_eq, targets4_0_eq, targets4_1_eq, e2, e3, e4,
    targets4_5_eq, targets4_6_eq, Nat.add_assoc]

theorem stage5 : Represents s6 6 (band5 0 6) := by
  have next := condensedStage s6 5 checked4 inputs5 fresh5 checked4_eq
    (by decide) (by decide) (by decide) (by decide) encoded5 fresh5_eq
  intro F
  rw [whole5, RetainBatch2752.radix_eq]
  exact next F

theorem append5 (F : RetainPacked2752.Output → ℕ) (lo mid hi : ℕ)
    (l : lo ≤ mid) (h : mid ≤ hi) :
    RetainBatch2752.value F (band5 lo hi) = RetainBatch2752.value F (band5 lo mid) + RetainBatch2752.value F (band5 (mid+1) hi) := by
  unfold band5
  rw [join_slice F 16 5 6 (by decide) (by decide) lo mid hi l h, append_eq]

end Sweep
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
