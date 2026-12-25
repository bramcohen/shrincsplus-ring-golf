import Uniform2752LightFittedTiles
import Uniform2754LightCachedTable

/-! UNTESTED. Share the same checked tag values between pricing and the strip totals, without changing the late stream inputs. -/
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


open _root_.Uniform2754.LightNumericBill
  (LiveTable JointStrip testTag cachedTable cachedTable_eq fittedStrip_price)
open _root_.Uniform2754.LightLiveFit (TagCache)

variable (base : Fin 28 → Fin 3 → ℕ → Menu) (cuts : Fin 28 → Thresholds)
  (cache : Fin 28 → Fin 3 → TagCache)

def cachedTiles (t : Fin 28) : TileData :=
  let f := fun i => cachedTable (t.val+1) i (seedStrips base cuts t i) (cache t i)
  { seedTile base cuts t with
    tags := fun i => (f i).tags
    slots := fun i => (f i).slots
    extra := fun i => (f i).extra
    hits := fun i => (f i).hits }

def SavedPrices : Prop :=
  ∀ t : Fin 28, 3 ≤ t.val → ∀ i, ∀ m < 5, ∀ n < 384,
    testTag (t.val+1) i (seedStrips base cuts t i) (cache t i) m n = true

theorem cachedTiles_price (ok : SavedPrices base cuts cache)
    (rows : LateRows (cachedTiles base cuts cache))
    (t : Fin 28) (lo : 3 ≤ t.val) (i : Fin 3) (k : ℕ) :
    (directFamily base (cachedTiles base cuts cache) rows t lo i k).priceCheck
      (t.val+1) i k = true := by
  let d := seedStrips base cuts t i
  let useTable := fun f : LiveTable =>
    ({ d k with tag := f.tags, slots := f.slots, extra := f.extra, hits := f.hits } : JointStrip)
  change (useTable (cachedTable (t.val+1) i d (cache t i))).priceCheck (t.val+1) i k = true
  rw [cachedTable_eq _ _ _ _ (ok t lo i)]
  exact fittedStrip_price (t.val+1) i d k

#print axioms cachedTiles_price
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
