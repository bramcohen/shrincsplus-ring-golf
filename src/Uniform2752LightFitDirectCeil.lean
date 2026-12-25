import Uniform2754LightFitTraceCeil
import Uniform2754LightFitStripRow
import Uniform2752LightDirectTerminal
import Uniform2752LightRowLimitsTerminal

/-! UNTESTED (never built; no toolchain). Port of the 2,753 module `Uniform2754LightFitDirectCeil` (copied unchanged: it contains no allowance numeral and calls no allowance-bearing theorem; only the imports point at the 2,752 ports). Original note: UNTESTED. The direct strip subtotals at the exact load from trace sum ceilings. -/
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


open Bands.Cohorts.ChainRim.Adjusted.Tight
open Forward.RoundedRates.Direct.Inverse.LeanBridge (binding)
open FittedLoad (Arrivals)
open _root_.Uniform2754.LightNumericBill (JointStrip TraceRows Strips)

open _root_.Uniform2754.LightNumericBill (fromStrips fromStrips_amount fillStrips_sum_le traceSum)

variable (base : Fin 28 → Fin 3 → ℕ → Menu) (data : Fin 28 → TileData)

/-- UNTESTED. The direct strip subtotal at a load `t.val >= 3` with the empty cache is at most `cap`, from termwise `traceSum` ceilings of
`directFamily` at the exact load `q = t.val + 1` and their sum. -/
theorem directTotals_sum_le (rows : LateRows data) (t : Fin 28) (lo : 3 ≤ t.val) (b : ℕ) (i : Fin 3) (ceiling : ℕ → ℕ) (cap : ℕ)
    (hk : ∀ k, k ≤ t.val + 1 →
      traceSum (t.val+1) i k (((directFamily base data rows t lo) i k).inputs k) b ≤ ceiling k)
    (hsum : _root_.Uniform2754.LightCost.sumTo ceiling (t.val+1+1) ≤ cap) :
    _root_.Uniform2754.LightCost.sumTo (directTotals base data rows (fun _ _ _ _ => none) t b i) (t.val+1+1) ≤ cap := by
  unfold directTotals
  rw [dif_pos lo]
  exact fillStrips_sum_le (t.val+1) (directFamily base data rows t lo) b i ceiling cap hk hsum

/-- UNTESTED. The amount of `receiptFields` at a later load and stage `b >= 1` is at most `cap`, from the trace sum ceilings of the exact
direct family. This is the per-stage amount bound that feeds `fitsRow_local`. -/
theorem receiptFields_amount_le (cuts : Fin 28 → Thresholds) (rows : LateRows (fittedTiles base cuts)) (p : Fin 3 → ℕ → Menu)
    (t : Fin 28) (lo : 3 ≤ t.val) (b : ℕ) (hb : 1 ≤ b) (i : Fin 3) (ceiling : ℕ → ℕ) (cap : ℕ)
    (hk : ∀ k, k ≤ t.val + 1 →
      traceSum (t.val+1) i k (((directFamily base (fittedTiles base cuts) rows t lo) i k).inputs k) b ≤ ceiling k)
    (hsum : _root_.Uniform2754.LightCost.sumTo ceiling (t.val+1+1) ≤ cap) :
    receiptFields base cuts rows p t i (35+b) ≤ cap := by
  unfold receiptFields
  rw [if_neg (by omega), fromStrips_amount _ _ _ b hb]
  exact directTotals_sum_le base (fittedTiles base cuts) rows t lo b i ceiling cap hk hsum

#print axioms directTotals_sum_le
#print axioms receiptFields_amount_le
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
