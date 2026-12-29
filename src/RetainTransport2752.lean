import RetainCommonProof2752
import RetainBands2752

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
open RetainPacked2752 (inRange regularGood regularRest regularColumns freshColumns
  regularList priceAt ordinaryPrice freshPrice youngList merged)
open RetainPacked2752.Products (common multiplier inject)
open RetainPacked2752 (Output Config mass)

def Represents (s : Config) (b : ℕ) (xs : RetainBatch2752.Batch Output) :=
  ∀ F : Output → ℕ, RetainBatch2752.value F (common s b) = RetainBatch2752.value F xs

theorem transport (s : Config) (b : ℕ) (xs : RetainBatch2752.Batch Output)
    (rep : Represents s b xs) (hu : s.u ≤ 64) (hq : s.q ≤ 28) (lo : 1 ≤ b) (hi : b ≤ 6) :
    Represents s (b+1) (inject s b xs) := by
  intro F
  let G : RetainPacked2752.Price := fun h _ w => F (h,w)
  have eq : F = priceAt G := by
    funext x
    cases x
    rfl
  rw [common, if_neg (by omega), RetainBatch2752.radix_eq, eq]
  simp only [inject, RetainPacked2752.cachedMerged_eq,
    merged_scaled (multiplier s.u s.q b) s.u b s.q G hu (by omega) hq]
  rw [rep (ordinaryPrice s.u b s.q G)]

end Sweep
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
