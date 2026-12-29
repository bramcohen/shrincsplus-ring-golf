import RetainColumnParts2752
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
open RetainPacked2752 (Output Column cachedRows cachedRows_eq)
open RetainPacked2752.Products (slice interval side fourParts value_parts)

theorem join_parts (F : Output → ℕ) (u b q : ℕ) (hb : b ≤ 7) (hq : q ≤ 28)
    (c : ℕ) (xs : RetainBatch2752.Batch Column) :
    RetainBatch2752.value F (slice u b q (interval c c) xs) = RetainBatch2752.value F (fourParts u b q c xs) := by
  let G : RetainPacked2752.Price := fun h _ w => F (h,w)
  have eq : F = RetainPacked2752.priceAt G := by funext x; cases x; rfl
  rw [fourParts, RetainBatch2752.radix_eq, eq]
  simp only [append_eq, Nat.add_assoc, slice_value G u b q hb hq]
  exact value_parts _ c xs

end Sweep
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
