import Uniform2752LightFitWarmPaid
import Uniform2754LightFitInitialRow
import Uniform2754LightFitRawSummary

/-! UNTESTED (never built; no toolchain). Port of the 2,753 module `Uniform2754LightFitThreePaid` (copied unchanged: it contains no allowance numeral and calls no allowance-bearing theorem; only the imports point at the 2,752 ports). Original note: UNTESTED. The load three interface of the warm paid terminal from raw root fields and positive stage amounts. -/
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

open _root_.Uniform2754.LightNumericBill (Payload rootFields)

variable (base : Fin 28 → Fin 3 → ℕ → Menu) (cuts : Fin 28 → Thresholds)
  (rows : LateRows (fittedTiles base cuts)) (p : Fin 3 → ℕ → Menu)

/-- UNTESTED. At load three `receiptFields` is the initial payload. -/
theorem receiptFields_three (t : Fin 28) (h2 : t.val = 2) : receiptFields base cuts rows p t = initialPayload p := by
  unfold receiptFields
  rw [if_pos h2]

/-- UNTESTED. The `third` premise of `terminal_of_warm_paid` from the raw root fields alone: below index thirty-six the initial payload is
`rootFields` of the raw base entries and folded hits of the neutral menu; the amount proof is irrelevant. -/
theorem third_of_raw (loc : Fin 28 → ℕ → Fin 3 → Payload)
    (h : ∀ t : Fin 28, t.val = 2 → ∀ i : Fin 3, ∀ n, n < 36 →
      rootFields (rawFields (FittedLoad.neutralMenu p)) (FittedLoad.foldedHits (FittedLoad.neutralMenu p)) i n = loc t 0 i i n) :
    ∀ t : Fin 28, t.val = 2 → ∀ i : Fin 3, ∀ n, n < 36 → receiptFields base cuts rows p t i n = loc t 0 i i n := by
  intro t h2 i n hn
  rw [receiptFields_three base cuts rows p t h2]
  have e : initialPayload p i n = rootFields (rawFields (FittedLoad.neutralMenu p))
      (FittedLoad.foldedHits (FittedLoad.neutralMenu p)) i n := by
    unfold initialPayload
    simp only [_root_.Uniform2754.LightNumericBill.threeFields, if_pos hn]
  rw [e]
  exact h t h2 i n hn

/-- UNTESTED. The `amount3` premise from the positive stage amount bounds of the initial trace: `traceAmount` at stage `b`, `b >= 1`, bounded by
the local amount. -/
theorem amount3_of_trace (loc : Fin 28 → ℕ → Fin 3 → Payload)
    (h : ∀ t : Fin 28, t.val = 2 → ∀ b, 0 < b → b < (if t.val+1 = 3 then 7 else 8) → ∀ i : Fin 3,
      traceAmount (FittedLoad.neutralMenu p) (FittedLoad.foldedTags (FittedLoad.neutralMenu p)) threeRows b i ≤ loc t b i i (35+b)) :
    ∀ t : Fin 28, t.val = 2 → ∀ b, 0 < b → b < (if t.val+1 = 3 then 7 else 8) → ∀ i : Fin 3,
      receiptFields base cuts rows p t i (35+b) ≤ loc t b i i (35+b) := by
  intro t h2 b hb hb8 i
  rw [receiptFields_three base cuts rows p t h2]
  have e : initialPayload p i (35+b) =
      traceAmount (FittedLoad.neutralMenu p) (FittedLoad.foldedTags (FittedLoad.neutralMenu p)) threeRows b i := by
    unfold initialPayload
    exact _root_.Uniform2754.LightNumericBill.threeFields_amount _ _ _ b hb i
  rw [e]
  exact h t h2 b hb hb8 i

#print axioms third_of_raw
#print axioms amount3_of_trace
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
