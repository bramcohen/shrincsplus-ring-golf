import Uniform2752LightRowLimitsTerminal
import Uniform2754LightFitsRow

/-! UNTESTED (never built; no toolchain). Port of the 2,753 module `Uniform2754LightFitReceiptParts` (copied unchanged: it contains no allowance numeral and calls no allowance-bearing theorem; only the imports point at the 2,752 ports). Original note: UNTESTED. The row certificates of the receipt split into the initial, root and positive parts. -/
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

open _root_.Uniform2754.LightNumericBill (fitsRow)
open _root_.Uniform2754.LightRootRead (pairedPacked)
open _root_.Uniform2754.LightRowPlan (Rows)

variable (base : Fin 28 → Fin 3 → ℕ → Menu) (cuts : Fin 28 → Thresholds)
  (rows : LateRows (fittedTiles base cuts)) (p : Fin 3 → ℕ → Menu)

/-- UNTESTED. The `each` premise of `terminal_of_row_limits` split into the three cases of `receiptFields`: the initial rows of load three
(`initialPayload`), the later root certificates at `b = 0`, and the later positive rows `0 < b < 8` (the per-strip amount bounds). -/
theorem each_of_parts (limits : Fin 28 → _root_.Uniform2754.LightRowPlan.Rows)
    (init : ∀ t : Fin 28, t.val = 2 → ∀ b, b < 7 → ∀ i : Fin 3,
      fitsRow pairedPacked (t.val+1) (initialPayload p) b i (limits t b i) = true)
    (root : ∀ t : Fin 28, 3 ≤ t.val → ∀ i : Fin 3,
      fitsRow pairedPacked (t.val+1) (receiptFields base cuts rows p t) 0 i (limits t 0 i) = true)
    (amount : ∀ t : Fin 28, 3 ≤ t.val → ∀ b, 0 < b → b < 8 → ∀ i : Fin 3,
      fitsRow pairedPacked (t.val+1) (receiptFields base cuts rows p t) b i (limits t b i) = true) :
    ∀ t : Fin 28, 2 ≤ t.val → ∀ b, b < (if t.val+1 = 3 then 7 else 8) → ∀ i,
      fitsRow pairedPacked (t.val+1) (receiptFields base cuts rows p t) b i (limits t b i) = true := by
  intro t ht b hb i
  by_cases h2 : t.val = 2
  · have e : receiptFields base cuts rows p t = initialPayload p := by
      unfold receiptFields
      rw [if_pos h2]
    rw [e]
    exact init t h2 b (by rw [if_pos (by omega)] at hb; exact hb) i
  · have h3 : 3 ≤ t.val := by omega
    by_cases h0 : b = 0
    · subst h0
      exact root t h3 i
    · rw [if_neg (by omega)] at hb
      exact amount t h3 b (Nat.pos_of_ne_zero h0) hb i

#print axioms each_of_parts
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
