import Uniform2752LightPackedPrices
import Uniform2754LightStripCert
import Uniform2754LightFitsRow
import Uniform2752LightCachedReceipts
import Uniform2752LightLoadReceipts
/-! UNTESTED (never built; no toolchain). Self-contained allowance-parametric copy of the 2,753 module `Uniform2754LightPackedPriceTerminal` (not imported): the allowance
`117578906000` is the argument `A`; proofs and allowance-free defs are copied from it. Original note: UNTESTED. The expensive proofs are local to a tag block, a strip digit or a charge. The global comparison reads only the load ceilings. -/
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


open _root_.Uniform2754.LightNumericBill (fitsRow receipt_le_of_fits receiptCheckAt)
open _root_.Uniform2754.LightLiveFit (testSaved_stripCacheOf)
open _root_.Uniform2754.LightRootRead (pairedPacked)
open _root_.Uniform2754.LightRowPlan (total)

theorem terminal_of_packed_prices_at (A : ℕ) (base : Fin 28 → Fin 3 → ℕ → Menu)
    (cuts : Fin 28 → Thresholds) (P : PackedPrices)
    (rows : LateRows (cachedTiles base cuts P.tagRows))
    (p : Fin 3 → ℕ → Menu)
    (tags : PriceBlocks base cuts P)
    (digits : StripDigits base cuts P rows)
    (limits : Fin 28 → _root_.Uniform2754.LightRowPlan.Rows) (caps : ℕ → ℕ)
    (first : ∀ b < 7, ∀ i, fitsRow pairedPacked 3 (initialPayload p) b i (limits 2 b i) = true)
    (later : ∀ t : Fin 28, 3 ≤ t.val → ∀ b < 8, ∀ i, fitsRow pairedPacked (t.val+1)
      (cachedPayload base cuts P.tagRows rows P.stripRows t) b i (limits t b i) = true)
    (loads : ∀ t : Fin 28, 2 ≤ t.val →
      _root_.Uniform2754.LightRowPlan.total (t.val+1) (limits t) ≤ caps (t.val+1) * 10^6)
    (room : receiptCheckAt (A := A) caps = true) :
    ∃ c : Fin 28 → ℕ,
      dutyPrice (naturalDeck gridUnit) ≤ ((∑ t, c t : ℕ) : ℚ) / 10^9 ∧
      (∑ t, c t) ≤ A := by
  refine terminal_of_cached_receipts_at (A := A) base cuts P.tagRows rows P.stripRows p
    (saved_of_blocks base cuts P tags) ?_ caps ?_ ?_ room
  · intro t lo i k hk
    exact testSaved_stripCacheOf (t.val+1) i k
      (directFamily base (cachedTiles base cuts P.tagRows) rows t lo i k)
      (P.sums t) hk (digits t lo i k hk)
  · exact receipt_le_of_fits pairedPacked 3 (initialPayload p) (limits 2)
      (caps 3) first (loads 2 (by decide))
  · intro t lo
    exact receipt_le_of_fits pairedPacked (t.val+1)
      (cachedPayload base cuts P.tagRows rows P.stripRows t) (limits t) (caps (t.val+1))
      (fun b hb => later t lo b (by rw [if_neg (by omega)] at hb; exact hb))
      (loads t (by omega))

#print axioms terminal_of_packed_prices_at
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

