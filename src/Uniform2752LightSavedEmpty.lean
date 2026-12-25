import Uniform2752LightCachedTiles

/-! UNTESTED. With no retained tag values the cache premise of `cachedTiles_price` is vacuous: `SavedPrices` holds for the
empty cache, so the price check of the cached tiles needs no supplied tag table. No `sorry`. -/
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
open _root_.Uniform2754.LightNumericBill (testTag)
open _root_.Uniform2754.LightLiveFit (TagCache)

variable (base : Fin 28 → Fin 3 → ℕ → Menu) (cuts : Fin 28 → Thresholds)

def emptyCache : Fin 28 → Fin 3 → TagCache := fun _ _ _ _ => none

theorem savedPrices_empty : SavedPrices base cuts (emptyCache) := by
  intro t _ i m _ n _
  simp [testTag, _root_.Uniform2754.LightLiveFit.savedTag, emptyCache]

theorem emptyPrice (rows : LateRows (cachedTiles base cuts emptyCache))
    (t : Fin 28) (lo : 3 ≤ t.val) (i : Fin 3) (k : ℕ) :
    (directFamily base (cachedTiles base cuts emptyCache) rows t lo i k).priceCheck
      (t.val+1) i k = true :=
  cachedTiles_price base cuts emptyCache (savedPrices_empty base cuts) rows t lo i k

#print axioms emptyPrice
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
