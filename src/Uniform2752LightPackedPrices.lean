import Uniform2752LightCachedReceipts
import Uniform2754LightPackedTagBlocks
import Uniform2754LightStripPack

/-! UNTESTED (never built; no toolchain). Port of the 2,753 module `Uniform2754LightPackedPrices` (copied unchanged: it contains no allowance numeral and calls no allowance-bearing theorem; only the imports point at the 2,752 ports). Original note: UNTESTED. One pair of integers selects each retained row. Only rows with positive width require a reduction proof. -/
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
  (StripCache tagBlock testTag_of_blocks traceSum)
open _root_.Uniform2754.LightLiveFit (TagCache packedFast stripCacheOf unpackFast)

structure PackedPrices where
  tags : Fin 28 → Fin 3 → ℕ → ℕ × ℕ
  sums : Fin 28 → ℕ → Fin 3 → ℕ × ℕ

def PackedPrices.tagRows (P : PackedPrices) (t : Fin 28) (i : Fin 3) : TagCache :=
  packedFast (P.tags t i)

def PackedPrices.stripRows (P : PackedPrices) (t : Fin 28) : StripCache :=
  stripCacheOf (t.val+1) (P.sums t)

variable (base : Fin 28 → Fin 3 → ℕ → Menu) (cuts : Fin 28 → Thresholds)
  (P : PackedPrices) (rows : LateRows (cachedTiles base cuts P.tagRows))

def PriceBlocks : Prop :=
  ∀ t : Fin 28, 3 ≤ t.val → ∀ i, ∀ m < 5, 0 < (P.tags t i m).1 → ∀ a < 24,
    tagBlock (t.val+1) i (seedStrips base cuts t i) (P.tags t i) m a = true

theorem saved_of_blocks (ok : PriceBlocks base cuts P) :
    SavedPrices base cuts P.tagRows :=
  fun t lo i m hm => testTag_of_blocks (t.val+1) i (seedStrips base cuts t i)
    (P.tags t i) m (ok t lo i m hm)

def StripDigits : Prop :=
  ∀ t : Fin 28, ∀ lo : 3 ≤ t.val, ∀ i, ∀ k ≤ t.val+1, ∀ b, 1 ≤ b → b ≤ 7 →
    0 < (P.sums t b i).1 →
    unpackFast (P.sums t b i).1 (P.sums t b i).2 k =
      traceSum (t.val+1) i k ((directFamily base (cachedTiles base cuts P.tagRows)
        rows t lo i k).inputs k) b

#print axioms saved_of_blocks
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
