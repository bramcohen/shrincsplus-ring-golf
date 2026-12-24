import Uniform2754LightPackedPriceTerminal
import Uniform2754LightPackedEmpty
import Uniform2754LightSweepCheck

/-! UNTESTED. `terminal_of_packed_prices` for the zero-width packed prices `emptyPacked`, with the late rows from one sweep
per width and load. The price blocks and strip digits are vacuous (`priceBlocks_empty`, `stripDigits_empty`), so the only
inputs left are the base menus, the cuts, the three-load menus `p`, the sweeps of loads `t >= 19`, and the per-load
limits with the receipt ceilings. No `sorry`. -/
/-! UNTESTED. The expensive proofs are local to a tag block, a strip digit or a charge. The global comparison reads only the load ceilings. -/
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
open _root_.Uniform2754.LightNumericBill (fitsRow receiptCheck sweepAux initialPayload)
open _root_.Uniform2754.LightRootRead (pairedPacked)
open _root_.Uniform2754.LightRowPlan (Rows)

theorem terminal_of_zero_width (base : Fin 28 → Fin 3 → ℕ → Menu)
    (cuts : Fin 28 → Thresholds) (p : Fin 3 → ℕ → Menu)
    (sweeps : ∀ t : Fin 28, 19 ≤ t.val → ∀ i,
      sweepAux (traceSetup t (cuts t) i) 6 0 ((traceSetup t (cuts t) i).state 0) = true)
    (limits : Fin 28 → Rows) (caps : ℕ → ℕ)
    (first : ∀ b < 7, ∀ i, fitsRow pairedPacked 3 (initialPayload p) b i (limits 2 b i) = true)
    (later : ∀ t : Fin 28, 3 ≤ t.val → ∀ b < 8, ∀ i, fitsRow pairedPacked (t.val+1)
      (cachedPayload base cuts emptyPacked.tagRows
        (lateOfSweeps (data := cachedTiles base cuts emptyPacked.tagRows) sweeps)
        emptyPacked.stripRows t) b i (limits t b i) = true)
    (loads : ∀ t : Fin 28, 2 ≤ t.val →
      _root_.Uniform2754.LightRowPlan.total (t.val+1) (limits t) ≤ caps (t.val+1) * 10^6)
    (room : receiptCheck caps = true) :
    ∃ c : Fin 28 → ℕ,
      dutyPrice (naturalDeck gridUnit) ≤ ((∑ t, c t : ℕ) : ℚ) / 10^9 ∧
      (∑ t, c t) ≤ 117578906000 :=
  terminal_of_packed_prices base cuts emptyPacked
    (lateOfSweeps (data := cachedTiles base cuts emptyPacked.tagRows) sweeps) p
    (priceBlocks_empty base cuts) (stripDigits_empty base cuts _) limits caps first later loads room

#print axioms terminal_of_zero_width
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
