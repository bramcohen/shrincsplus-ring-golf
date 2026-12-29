import RetainCondense2752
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
open RetainPacked2752 (youngList mass regularGood regularRest freshColumns Config)
open RetainPacked2752.Products (inject multiplier)

theorem condensedStage (s : Config) (b : ℕ) (xs : RetainBatch2752.Batch Output)
    (ordinary fresh : RetainBatch2752.Batch Column)
    (rep : Represents s b xs) (hu : s.u ≤ 64) (hq : s.q ≤ 28) (lo : 1 ≤ b) (hi : b ≤ 6)
    (reg : RetainPacked2752.Encodes s.u b s.q xs ordinary)
    (start : RetainBatch2752.expand (freshColumns s.q)
      (youngList s.u b s.q (mass s (b-1))) = fresh) :
    Represents s (b+1) (cachedRows s.u b s.q
      (ordinary ++ RetainBatch2752.scale (multiplier s.u s.q b) fresh)) := by
  intro F
  let G : RetainPacked2752.Price := fun h _ w => F (h,w)
  have eq : F = RetainPacked2752.priceAt G := by funext x; cases x; rfl
  have next := staged s b xs _ fresh rep hu hq lo hi rfl reg.2 start
  rw [next F, eq, cachedRows_eq, render_eq _ _ _ G (by omega) hq,
    render_eq _ _ _ G (by omega) hq, append_eq, append_eq, reg.1]

end Sweep
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
