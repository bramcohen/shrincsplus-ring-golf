import RetainColumnBands2752
import RetainTransport2752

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
open RetainPacked2752.Products (slice interval value_interval)

theorem slice_value (F : RetainPacked2752.Price) (u b q : ℕ) (hb : b ≤ 7) (hq : q ≤ 28)
    (p : Column → Bool) (xs : RetainBatch2752.Batch Column) :
    RetainBatch2752.value (RetainPacked2752.priceAt F) (slice u b q p xs) =
      RetainBatch2752.value (perColumn u b q F) (xs.filter fun x => p x.1) := by
  rw [slice, RetainBatch2752.radix_eq, cachedRows_eq, render_eq u b q F hb hq]
  <;> rfl

theorem join_slice (F : Output → ℕ) (u b q : ℕ) (hb : b ≤ 7) (hq : q ≤ 28)
    (lo mid hi : ℕ) (hl : lo ≤ mid) (hh : mid ≤ hi) (xs : RetainBatch2752.Batch Column) :
    RetainBatch2752.value F (slice u b q (interval lo hi) xs) =
      RetainBatch2752.value F (slice u b q (interval lo mid) xs ++ slice u b q (interval (mid+1) hi) xs) := by
  let G : RetainPacked2752.Price := fun h _ w => F (h,w)
  have eq : F = RetainPacked2752.priceAt G := by funext x; cases x; rfl
  rw [eq, append_eq, slice_value G u b q hb hq, slice_value G u b q hb hq,
      slice_value G u b q hb hq]
  exact value_interval _ lo mid hi hl hh xs

open RetainPacked2752 (youngList mass regularGood regularRest freshColumns Config)
open RetainPacked2752.Products (inject multiplier)

theorem staged (s : Config) (b : ℕ) (xs : RetainBatch2752.Batch Output)
    (ordinary fresh : RetainBatch2752.Batch Column)
    (rep : Represents s b xs) (hu : s.u ≤ 64) (hq : s.q ≤ 28) (lo : 1 ≤ b) (hi : b ≤ 6)
    (reg : RetainBatch2752.expand (regularGood s.u b s.q) xs = ordinary)
    (empty : RetainBatch2752.expand (regularRest s.u b s.q) xs = [])
    (start : RetainBatch2752.expand (freshColumns s.q)
      (youngList s.u b s.q (mass s (b-1))) = fresh) :
    Represents s (b+1) (cachedRows s.u b s.q
      (ordinary ++ RetainBatch2752.scale (multiplier s.u s.q b) fresh)) := by
  intro F
  let G : RetainPacked2752.Price := fun h _ w => F (h,w)
  have eq : F = RetainPacked2752.priceAt G := by funext x; cases x; rfl
  rw [transport s b xs rep hu hq lo hi F, inject, RetainPacked2752.cachedMerged_eq,
    RetainPacked2752.merged, reg, empty, List.append_nil, eq, cachedRows_eq,
    render_eq _ _ _ G (by omega) hq, render_eq _ _ _ G (by omega) hq,
    append_eq, append_eq, ← start, expand_eq, RetainBatch2752.scale_eq,
    RetainBatch2752.scale_eq, expand_eq]

end Sweep
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
