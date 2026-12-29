import RetainColumnPartsProof2752
import RetainSixthJoin62752
import RetainFifthJoinProof62752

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

theorem checked5_eq : Represents s6 6 checked5 := by
  intro F
  have e2 : RetainBatch2752.value F (band5 2 2) = RetainBatch2752.value F targets5_2 := by
    rw [band5, join_parts F 16 5 6 (by decide) (by decide) 2 full5, parts5_2]
  have e3 : RetainBatch2752.value F (band5 3 3) = RetainBatch2752.value F targets5_3 := by
    rw [band5, join_parts F 16 5 6 (by decide) (by decide) 3 full5, parts5_3]
  have e4 : RetainBatch2752.value F (band5 4 4) = RetainBatch2752.value F targets5_4 := by
    rw [band5, join_parts F 16 5 6 (by decide) (by decide) 4 full5, parts5_4]
  rw [stage5 F, RetainPacked2752.sevenBands band5 F (append5 F)]
  simp only [checked5, append_eq, targets5_0_eq, targets5_1_eq, e2, e3, e4,
    targets5_5_eq, targets5_6_eq, Nat.add_assoc]

theorem stage6 : Represents s6 7 (band6 0 6) := by
  have next := condensedStage s6 6 checked5 inputs6 fresh6 checked5_eq
    (by decide) (by decide) (by decide) (by decide) encoded6 fresh6_eq
  intro F
  rw [whole6, RetainBatch2752.radix_eq]
  exact next F

theorem append6 (F : RetainPacked2752.Output → ℕ) (lo mid hi : ℕ)
    (l : lo ≤ mid) (h : mid ≤ hi) :
    RetainBatch2752.value F (band6 lo hi) = RetainBatch2752.value F (band6 lo mid) + RetainBatch2752.value F (band6 (mid+1) hi) := by
  unfold band6
  rw [join_slice F 16 6 6 (by decide) (by decide) lo mid hi l h, append_eq]

end Sweep
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
