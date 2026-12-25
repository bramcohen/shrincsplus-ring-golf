import Uniform2752LightPackedPrices

/-! UNTESTED. The packed prices with every row of width zero: `emptyPacked` has no retained tag or strip row, so
`priceBlocks_empty` and `stripDigits_empty` hold vacuously (only rows of positive width need a proof), and its tag and
strip caches have no entries. No `sorry`. -/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000
namespace BankLoad

open _root_.Uniform2754.LightLiveFit (packedFast stripCacheOf)

def emptyPacked : PackedPrices where
  tags := fun _ _ _ => (0, 0)
  sums := fun _ _ _ => (0, 0)

variable (base : Fin 28 → Fin 3 → ℕ → Menu) (cuts : Fin 28 → Thresholds)

theorem priceBlocks_empty : PriceBlocks base cuts emptyPacked := by
  intro t _ i m _ h
  exact absurd h (Nat.lt_irrefl 0)

theorem stripDigits_empty (rows : LateRows (cachedTiles base cuts emptyPacked.tagRows)) :
    StripDigits base cuts emptyPacked rows := by
  intro t _ i k _ b _ _ h
  exact absurd h (Nat.lt_irrefl 0)

theorem tagRows_empty (t : Fin 28) (i : Fin 3) (m n : ℕ) : emptyPacked.tagRows t i m n = none := by
  simp [PackedPrices.tagRows, emptyPacked, _root_.Uniform2754.LightLiveFit.packedFast]

theorem stripRows_empty (t : Fin 28) (b : ℕ) (i : Fin 3) (k : ℕ) :
    emptyPacked.stripRows t b i k = none := by
  simp [PackedPrices.stripRows, emptyPacked, stripCacheOf]

#print axioms priceBlocks_empty
#print axioms stripDigits_empty
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
